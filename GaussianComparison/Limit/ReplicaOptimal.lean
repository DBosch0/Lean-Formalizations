/- Specialisation to the one-level path used in Proposition 10.16. -/
import GaussianComparison.Limit.ReplicaLeft
import GaussianComparison.Limit.ReplicaGood
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode

def tstar (α γ : ℝ) := us α (sq α γ) / (2 * cs α (sq α γ))

set_option maxHeartbeats 800000 in
theorem optimal_outer {α γ τ2 : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hτ : tau2min α γ ≤ τ2) :
    let A := A0star α γ
    let B := B0star α γ
    let κ := kstar α γ
    0 ≤ A ∧ Cf (√B) < γ ∧ κ*√α*√A = slope (√B) ∧
    α*κ*Jt α γ A τ2 κ = γ + peakRate (√B) + (κ*√α*√τ2)^2/2 := by
  intro A B κ
  have hα0 : 0 < α := by linarith
  obtain ⟨hB0,hB1,_,hk,_,_,_,_,hexp⟩ := hier_opt hα hγ
  change 0 < κ at hk
  change 0 ≤ B at hB0
  change B < 1 at hB1
  have h1B : 0 < 1-B := by exact sub_pos.mpr hB1
  have hτpos := (Pform_opt_le hα hγ hτ).1.trans_le hτ
  -- `𝖩_t` at `v = √B`
  have hsB : √B ^ 2 = B := sq_sqrt hB0
  have hvg : √B ≤ vgam γ := by
    rw [vgam]; exact sqrt_le_sqrt (by linarith)
  have hρ : 2 * γ + log (1 - √B ^ 2) ≤ log (1 + α * κ ^ 2 * (1 - √B ^ 2) * τ2) := by
    rw [hsB]
    have hge : (1 - B) * exp (2 * γ) ≤ 1 + α * κ ^ 2 * (1 - B) * τ2 := by
      have h1 : α * κ ^ 2 * (1 - B) * tau2min α γ = (1 - B) * exp (2 * γ) - 1 := by
        have : tau2min α γ = ((1 - B) * exp (2 * γ) - 1) / (α * κ ^ 2 * (1 - B)) := rfl
        rw [this]; field_simp
      have h2 : α * κ ^ 2 * (1 - B) * tau2min α γ ≤ α * κ ^ 2 * (1 - B) * τ2 :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
      linarith
    calc 2 * γ + log (1 - B) = log ((1 - B) * exp (2 * γ)) := by
          rw [log_mul h1B.ne' (exp_pos _).ne', log_exp]; ring
      _ ≤ _ := log_le_log (by positivity) hge
  have hJt := Jt_ge (γ := γ) hα0 hk hτpos hB0 hB1 (sqrt_nonneg B) hvg (by rw [hsB]; exact hB1) hρ
  have hA0 : (√B) ^ 2 / (α * κ ^ 2 * (1 - B) ^ 2) = A0star α γ := by rw [hsB]; rfl
  rw [hA0, hsB] at hJt
  have hD : B / (2 * (1 - B)) + (1 / 2) * log (1 - B) = Dcost B := rfl
  dsimp only at hJt
  rw [add_assoc γ,hD] at hJt
  have ha : A = B/(α*κ^2*(1-B)^2) := rfl
  have hA : 0 ≤ A := by rw [ha]; exact div_nonneg hB0 (by positivity)
  have he : Jt α γ A τ2 κ = κ / 2 * (A + τ2 - A * B) + (γ + Dcost B) / (α * κ) :=
    le_antisymm (Jt_le hα0 hk hτpos hA hB1).2 hJt
  refine ⟨hA,?_,?_,?_⟩
  · have hl := log_lt_log (exp_pos _) hexp
    rw [log_exp] at hl
    unfold Cf
    rw [hsB]
    linarith
  · unfold slope
    rw [hsB]
    have hn : 0 ≤ B := hB0
    have hk' : 0 < κ := hk
    rw [ha,Real.sqrt_div hn,Real.sqrt_mul (mul_nonneg hα0.le (sq_nonneg κ)),Real.sqrt_mul hα0.le,
      sqrt_sq hk'.le,sqrt_sq h1B.le]
    field_simp
  rw [he,peakRate,slope,Cf,hsB,Dcost,ha,mul_pow,mul_pow,sq_sqrt hα0.le,sq_sqrt hτpos.le]
  have hk' : 0 < κ := hk
  field_simp
  ring_nf
  rw [hsB]
  ring

theorem optimal_left {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ)
    (hu : us α (sq α γ) = ue α) :
    leftTarget (B0star α γ) (tstar α γ) = A0star α γ := by
  obtain ⟨hB0,hB1,ht,hk,hkeq,hcw,hw0,_,_⟩ := hier_opt hα hγ
  let B := B0star α γ
  let t := tstar α γ
  let s := sq α γ
  have hc : 0 < 1-B := sub_pos.mpr hB1
  have ht' : 0 < t := ht
  have hh : axial B t ^ 2 + radialVar B t = s := hcw
  have hs : 0 < s := by
    have hw : 0 < radialVar B t := hw0
    rw [← hh]; positivity
  have he : kstar α γ = 2*t*√s := hkeq
  have hx : 2*t*(1-B) = ue α := by
    have hu' : us α s = ue α := hu
    change 2*(us α s / (2*cs α s))*(1-B) = _
    have hb : 1-B = cs α s := by change 1-(1-cs α s) = _; ring
    rw [hb,hu']
    rw [hb] at hc
    field_simp
  have ha : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hu2 : α * (ue α)^2 = (1 + ue α)^2 := by
    rw [ue]; field_simp [(by linarith : √α - 1 ≠ 0)]
    nlinarith [sq_sqrt (by linarith : 0 ≤ α)]
  have heq : α * kstar α γ ^ 2 * (1-B)^2 = (1+2*t*(1-B))^2*s := by
    rw [he,mul_pow,sq_sqrt hs.le,hx,← hu2,← hx]; ring
  change axial B t ^ 2 / (axial B t ^ 2 + radialVar B t) = B / (α*kstar α γ^2*(1-B)^2)
  rw [hh,heq,axial,div_pow,sq_sqrt hB0,div_div]

theorem auxiliary_optimal {α γ τ2 β ε ξ ρ : ℝ} (hα : 1 < α) (hγ : 0 < γ)
    (hu : us α (sq α γ) = ue α) (hτ : tau2min α γ ≤ τ2) (hb : kstar α γ < β)
    (s r : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1)) (hr : Tendsto r atTop (𝓝 1))
    (he : 0 < ε) (hx : 0 < ξ) (hρ : 0 < ρ) :
    let A := A0star α γ
    let B := B0star α γ
    let κ := kstar α γ
    (∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      let μ := innerLaw hn κ B (s n)
      (μ.prod μ).real {z | ε ≤ |leftPair hn B (s n) z - A|} ≤ ξ) ∧
    (∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p,
      (codeMeas p (Mcode γ p)).real
        {C | ξ < rightError hp (√A*r p) (√τ2) (κ*√α) (β*√α) (√B) ε C} ≤ ρ) := by
  intro A B κ
  obtain ⟨hb0,hb1,ht,hk,hkeq,hcw,_,_,_⟩ := hier_opt hα hγ
  obtain ⟨ha,hgap,hslope,hj⟩ := optimal_outer hα hγ hτ
  have ha0 : 0 < α := by linarith
  constructor
  · have hh : κ = 2*tstar α γ*√((axial B (tstar α γ))^2+radialVar B (tstar α γ)) := by
      rw [show (axial B (tstar α γ))^2+radialVar B (tstar α γ) = sq α γ from hcw]
      exact hkeq
    have hl := left_concentration hb0 hb1 ht hk hh he hx s hs
    change ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, _ at hl
    have heq : A = leftTarget B (tstar α γ) := (optimal_left hα hγ hu).symm
    rw [heq]
    exact hl
  have hτ' := (Pform_opt_le hα hγ hτ).1.trans_le hτ
  exact right_concentration ha0 hγ hk ha hτ' (mul_lt_mul_of_pos_right hb (sqrt_pos.mpr ha0))
    (sqrt_nonneg B) (by rw [← sqrt_one]; exact sqrt_lt_sqrt hb0 hb1) hgap hslope hj (fun p => √A*r p)
    (by simpa using hr.const_mul (√A)) he hx hρ
end GaussianComparison.Limit.Replica
