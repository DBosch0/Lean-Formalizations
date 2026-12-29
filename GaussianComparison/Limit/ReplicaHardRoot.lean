/- Hard outer minimisers, averaged over both the random code and the common root. -/
import GaussianComparison.Limit.ReplicaHardIndex
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode
attribute [local instance] code_prob

local instance words_nonempty (γ : ℝ) (p : ℕ) : Nonempty (Fin (Mcode γ p)) :=
  ⟨⟨0,Mcode_pos ..⟩⟩

theorem winner_concentration {α γ τ2 ε ξ ρ : ℝ} (hα : 1 < α) (hγ : 0 < γ)
    (ht : tau2min α γ ≤ τ2) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 1))
    (he : 0 < ε) (hx : 0 < ξ) (hρ : 0 < ρ) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p, (codeMeas p (Mcode γ p)).real
      {C | ξ < hardError (B0star α γ) (√τ2) (kstar α γ*√α) ε
        (rootField hp (√(A0star α γ)*s p) C) C} ≤ ρ := by
  obtain ⟨hb0,hb1,_,hk,_⟩ := hier_opt hα hγ
  obtain ⟨ha,hgap,hslope,hj⟩ := optimal_outer hα hγ ht
  have ha0 : 0 < α := by linarith
  have ht' := (Pform_opt_le hα hγ ht).1.trans_le ht
  refine index_concentration ha0 hγ hk ha ht' (sqrt_nonneg (B0star α γ))
    (by rw [← sqrt_one]; exact sqrt_lt_sqrt hb0 hb1) hgap hslope hj
    (fun p => √(A0star α γ)*s p) (by simpa using hs.const_mul (√(A0star α γ)))
    (fun p hp C => hardIndex (rootField hp (√(A0star α γ)*s p) C)
      (bulkField (√τ2) C) (kstar α γ*√α)) ?_ he hx hρ
  intro p hp C _
  obtain ⟨h0,h1,h2⟩ := hard_probs (rootField hp (√(A0star α γ)*s p) C)
    (bulkField (√τ2) C) (kstar α γ*√α)
  refine ⟨h0,h1,fun D hD hd i => (h2 i).trans ?_⟩
  rw [hardZ_eq]
  exact div_le_div_of_nonneg_left (exp_pos _).le hD hd

def hardCode (γ A B τ k ε : ℝ) (p : ℕ) (s : ℝ) :=
  if hp : 0 < p then ∫ C, hardError B τ k ε (rootField hp (√A*s) C) C ∂codeMeas p (Mcode γ p)
  else 0

theorem hardCode_meas (γ A B τ k ε : ℝ) {p : ℕ} (hp : 0 < p) :
    Measurable (hardCode γ A B τ k ε p) := by
  unfold hardCode
  simp only [dite_eq_left hp]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  have hm : Measurable (fun z : ℝ × Code p (Mcode γ p) => rootField hp (√A*z.1) z.2) := by
    unfold rootField; fun_prop
  exact (hardError_meas hm measurable_snd B τ k ε).stronglyMeasurable

theorem hardCode_box (γ A B τ k ε : ℝ) {p : ℕ} (hp : 0 < p) (s : ℝ) :
    hardCode γ A B τ k ε p s ∈ Icc (0:ℝ) 1 := by
  rw [hardCode,dite_eq_left hp]
  constructor
  · exact integral_nonneg fun C => (hardError_box ..).1
  · apply le_trans (le_abs_self _)
    rw [← norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
    filter_upwards with C
    rw [norm_eq_abs,abs_of_nonneg (hardError_box ..).1]
    exact (hardError_box ..).2

def hardMean (γ A B τ k ε : ℝ) (p : ℕ) :=
  ∫ g, hardCode γ A B τ k ε p (radiusRatio g) ∂gaussPi p

theorem hard_root_limit {α γ τ2 ε : ℝ} (hα : 1 < α) (hγ : 0 < γ)
    (ht : tau2min α γ ≤ τ2) (he : 0 < ε) :
    Tendsto (hardMean γ (A0star α γ) (B0star α γ) (√τ2) (kstar α γ * √α) ε)
      atTop (𝓝 0) := by
  refine gaussian_average _ (fun _ hp => hardCode_meas _ _ _ _ _ _ hp)
    (fun _ hp => hardCode_box _ _ _ _ _ _ hp) ?_
  intro s hs
  refine tendsto_order.mpr ⟨fun _ h => ?_,fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with j hj
    exact h.trans_le (hardCode_box _ _ _ _ _ _ hj _).1
  · have hd : 0 < a/3 := by positivity
    filter_upwards [winner_concentration hα hγ ht hs he hd hd,
      eventually_gt_atTop 0] with j h hj
    rw [hardCode,dite_eq_left hj]
    exact (small_mean (fun C => hardError_box _ _ _ _ _ C) hd (h hj)).trans_lt (by linarith)
end GaussianComparison.Limit.Replica
