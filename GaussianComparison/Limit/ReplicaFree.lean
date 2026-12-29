/- The soft leaf normalizer inherits the hard maximum lower rate. -/
import GaussianComparison.Limit.ReplicaOuter
import GaussianComparison.Limit.ReplicaCaps
import GaussianComparison.Limit.HierCodeLim
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
variable {p m : ℕ}

def rootField (hp : 0 < p) (a : ℝ) (C : Fin m → Mat p 1) (i : Fin m) :=
  a * √p * C i ⟨0,hp⟩ 0
def bulkField (τ : ℝ) (C : Fin m → Mat p 1) (i : Fin m) (k : Fin p) :=
  τ * C i k 0

theorem outer_field (hp : 0 < p) (a τ : ℝ) (C : Fin m → Mat p 1) (i : Fin m) (z : Fin p → ℝ) :
    field (rootField hp a C) (bulkField τ C) i z = tX hp a τ z (C i) := by
  unfold field rootField bulkField tX ip dotProduct
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

theorem outer_exponent (hp : 0 < p) (a τ k : ℝ) (C : Fin m → Mat p 1)
    (i : Fin m) (h : sqn (C i) = p) :
    k * rootField hp a C i + k^2*(bulkField τ C i ⬝ᵥ bulkField τ C i)/2 =
    p * (k*a*cosine (HierCode.e0 hp) (C i) + (k*τ)^2/2) := by
  have he : bulkField τ C i ⬝ᵥ bulkField τ C i = τ^2 * p := by
    conv_rhs => rw [← h,sqn_eq,mul_sum]
    unfold dotProduct bulkField
    exact sum_congr rfl fun _ _ => by ring
  rw [he,cosine,ip_e0,rootField,mul_add,mul_left_comm (↑p:ℝ) (k*a),
    ← mul_div_assoc,show (p:ℝ) * C i ⟨0,hp⟩ 0 / √p = √p * C i ⟨0,hp⟩ 0 by
      rw [div_eq_iff (by positivity),mul_right_comm,← pow_two,sq_sqrt (Nat.cast_nonneg p)]]
  ring

theorem hard_shift [Nonempty (Fin m)] (hp : 0 < p) {k : ℝ} (hk : 0 < k)
    (a a' τ : ℝ) (C : Fin m → Mat p 1) (hc : ∀ i, sqn (C i) = p) :
    exp (-(p*(k*|a-a'|))) * Ztl hp k a τ C ≤
      Ztl hp k a' τ C := by
  unfold Ztl
  rw [← integral_const_mul]
  apply integral_mono ((integrable_Ztl hp k a τ C).const_mul _) (integrable_Ztl hp k a' τ C)
  intro z
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => tX hp a τ z (C i))
  dsimp only at hi ⊢
  rw [← hi,← exp_add,exp_le_exp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_ciSup
    (Set.finite_range (fun j => tX hp a' τ z (C j))).bddAbove i) hk.le)
  have hc' : |C i ⟨0,hp⟩ 0| ≤ √p := by
    apply Real.abs_le_sqrt
    have hu := hc i
    rw [sqn_eq] at hu
    exact (single_le_sum (f := fun j => C i j 0 ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)).trans hu.le
  have hx : (a-a') * (√p*C i ⟨0,hp⟩ 0) ≤ |a-a'| * p := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left hc' (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg _))
  unfold tX
  linarith [mul_le_mul_of_nonneg_left hx hk.le]

theorem hard_lower [Nonempty (Fin m)] (hp : 0 < p) {k b : ℝ} (hk : 0 < k) (hb : k < b)
    (a a' τ : ℝ) (C : Fin m → Mat p 1) (hc : ∀ i, sqn (C i) = p) :
    exp (-(p*(k*|a-a'|))) * Ztl hp k a τ C ≤
      N (rootField hp a' C) (bulkField τ C) b k := by
  have hb' := hk.trans hb
  refine (hard_shift hp hk a a' τ C hc).trans ?_
  unfold Ztl N
  apply integral_mono (integrable_Ztl hp k a' τ C) (tilt_integrable _ _ hb hb')
  intro z
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => tX hp a' τ z (C i))
  have hs : exp (b*tX hp a' τ z (C i)) ≤ Z (rootField hp a' C) (bulkField τ C) b z := by
    rw [← outer_field]
    exact single_le_sum (f := fun j => exp (b * field (rootField hp a' C) (bulkField τ C) j z))
      (fun _ _ => (exp_pos _).le) (mem_univ i)
  refine le_trans ?_ (Real.rpow_le_rpow (exp_pos _).le hs (div_pos hk hb').le)
  dsimp only at hi ⊢
  rw [← hi,← exp_mul,
    show b * tX hp a' τ z (C i) * (k/b) = k * tX hp a' τ z (C i) by field_simp]

theorem hard_normalizer {α γ κ A τ2 ε η : ℝ} (ha : 0 < α) (hg : 0 < γ)
    (hk : 0 < κ) (hA : 0 ≤ A) (ht : 0 < τ2) (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p, ∀ a : ℝ, κ*√α*|√A-a| ≤ ε/3 →
      (codeMeas p (Mcode γ p)).real {C | (∀ i, sqn (C i) = p) ∧
        Ztl hp (κ*√α) a √τ2 C <
          exp (p*(α*κ*Jt α γ A τ2 κ - ε))} ≤ η := by
  obtain ⟨v,ζ,b',w,hv,hζ,hb',hw,hvw,hvγ,hval⟩ :=
    exists_tiltJ_gt ha hk ht hg hA (by positivity : 0 < ε/3)
  obtain ⟨δ,hδ,hl⟩ := tilt_lower_pt (sqrt_nonneg A) (sqrt_pos.mpr ht)
    (by positivity : 0 < κ*√α) hv hζ hb' hw hvw hvγ (lt_min (by positivity : 0 < ε/3) hη)
  filter_upwards [hl] with p h hp a hnear
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0,Mcode_pos γ p⟩⟩
  have := isProbabilityMeasure_shellUnif p
  have : IsProbabilityMeasure (codeMeas p (Mcode γ p)) := by unfold codeMeas; infer_instance
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((h hp (κ*√α)
    (sub_le_self _ hδ.le)).trans (min_le_right ..))
  rintro C ⟨hc,hn⟩
  rw [Set.mem_ofPred_eq]
  apply lt_of_not_ge
  intro hc'
  have hl' := hard_shift hp (by positivity : 0 < κ*√α) (√A) a (√τ2) C hc
  apply hn.not_ge
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hc' (exp_pos _).le).trans hl')
  rw [← exp_add,exp_le_exp]
  have hs := min_le_left (ε/3) η
  linarith [mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_left hval.le (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg p)]
theorem normalizer_lower {α γ κ A τ2 ε η b : ℝ} (ha : 0 < α) (hg : 0 < γ)
    (hk : 0 < κ) (hA : 0 ≤ A) (ht : 0 < τ2) (hb : κ*√α < b) (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p, ∀ a : ℝ, κ*√α*|√A-a| ≤ ε/3 →
      (codeMeas p (Mcode γ p)).real {C | (∀ i, sqn (C i) = p) ∧
        N (rootField hp a C) (bulkField √τ2 C) b (κ*√α) <
          exp (p*(α*κ*Jt α γ A τ2 κ - ε))} ≤ η := by
  filter_upwards [hard_normalizer ha hg hk hA ht he hη] with p h hp a hnear
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0,Mcode_pos ..⟩⟩
  have := isProbabilityMeasure_shellUnif p
  have : IsProbabilityMeasure (codeMeas p (Mcode γ p)) := by unfold codeMeas; infer_instance
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h hp a hnear)
  rintro C ⟨hc,hl⟩
  have hle := hard_lower hp (by positivity : 0 < κ*√α) hb a a (√τ2) C hc
  simp only [sub_self,abs_zero,mul_zero,neg_zero,exp_zero,one_mul] at hle
  exact ⟨hc,hle.trans_lt hl⟩
end GaussianComparison.Limit.Replica
