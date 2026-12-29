/- Fixed grid cells follow from the global Marchenko–Pastur law.
No uniform convergence of the empirical distribution is needed. -/
import GaussianComparison.Limit.EdgeGrid
import GaussianComparison.Limit.EdgeClassical
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

open FiniteRank

theorem mp_grid {α : ℝ} (ha : 1 < α) :
    ∃ C ≥ (1:ℝ), ∀ k ≥ (1:ℝ), PhiM α (wm α+2/k^20)+1/k^30 ≤ C/k^30 := by
  obtain ⟨K,hK,hm⟩ := PhiM_edge_uniform ha le_rfl
  have hk : 0 < K := by linarith
  refine ⟨√(8*K)+1,by linarith [sqrt_nonneg (8*K)],?_⟩
  intro k hk'
  have hk0 : 0 < k := by linarith
  have he := hm α ⟨le_rfl,le_rfl⟩ (2/k^20) (by positivity)
  rw [add_div]
  refine add_le_add_left ?_ _
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [div_pow,Real.sq_sqrt (by positivity)]
  exact he.trans_eq (by field_simp; ring)

private theorem coarse_grid {k C D t : ℝ} (hk : 1 ≤ k) (hc : 1 ≤ C)
    (hd : 2^20*C ≤ D) (ht : 0 ≤ t) (h : 1 ≤ t*(k+1)^20) :
    C/k^30 ≤ D*t/k^8 := by
  have hk0 : 0 < k := by linarith
  have hc0 : 0 < C := by linarith
  have hl := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show k+1 ≤ 2*k by linarith) 20) ht)
  rw [mul_pow] at hl
  have he : C ≤ D*t*k^20 := by
    linarith [mul_le_mul_of_nonneg_left hl hc0.le,mul_le_mul_of_nonneg_right hd
      (show 0 ≤ t*k^20 by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by decide))
    (mul_nonneg (by linarith) ht)

theorem fixed_cell {α C D : ℝ} {n p : ℕ → ℕ} (ha : 1 < α) (hs : Sizes α n p)
    (hc : 1 ≤ C) (hd : 2^20*C ≤ D)
    (hm : ∀ k ≥ (1:ℝ), PhiM α (wm α+2/k^20)+1/k^30 ≤ C/k^30) (k : ℕ) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) (fun j => cell D (n j) (p j) k) := by
  by_cases hk : 1 ≤ (k:ℝ)
  case neg =>
    unfold ProbTo0
    simp [cell,hk]
  have hk0 : 0 < (k:ℝ) := by linarith
  have ha0 : 0 < α := by linarith
  have hw := wm_pos ha
  have h1 := bottom_window ha hs (show 0 < 1/(k:ℝ)^20 by positivity)
  have h2 := cnt_upper ha hs (show 0 ≤ wm α+2/(k:ℝ)^20 by positivity)
    (show 0 < 1/(k:ℝ)^30 by positivity)
  have hp : Tendsto (fun j => (p j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  refine probTo0_of_subset ?_ (probTo0_union h1 h2)
  filter_upwards [hp.eventually_ge_atTop ((k+1:ℝ)^48)] with j hj
  rintro X ⟨_,_,i,hi,t,ht,hkt,he,hbad⟩
  by_contra hn
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_le] at hn
  have hi' (l) : dW α X i ≤ dW α X l := div_le_div_of_nonneg_right (hi l) ha0.le
  have hul := (abs_le.mp (le_of_not_gt fun h => hn.1 ⟨i,hi',h⟩)).2
  have hh : Ridge.eig X i ≤ (wm α + 1/(k:ℝ)^20)*α :=
    (div_le_iff₀ ha0).mp (by change dW α X i ≤ _; linarith)
  have hcnt : (neighbours (Ridge.eig X) i t).card ≤ cntX X (α*(wm α+2/(k:ℝ)^20)) := by
    rw [cntX_eq]
    refine card_le_card fun l hl => mem_filter.mpr ⟨mem_univ _,?_⟩
    have hu := (mem_filter.mp hl).2
    have hv : 1/(k:ℝ)^20 ≤ 1/(k:ℝ)^20*α := le_mul_of_one_le_right (by positivity) ha.le
    linarith [show 2/(k:ℝ)^20*α = 2*(1/(k:ℝ)^20*α) by ring]
  have hu := (hn.2.trans_le (hm k hk)).trans_le
    (coarse_grid hk hc hd ht (he.resolve_right hj.not_gt))
  have hp' : (0:ℝ) < p j := by exact_mod_cast (hs.pos j).2
  have hh' := (div_lt_iff₀ hp').mp hu
  have hcast : ((neighbours (Ridge.eig X) i t).card:ℝ) ≤ cntX X (α*(wm α+2/(k:ℝ)^20)) :=
    Nat.cast_le.mpr hcnt
  linarith [show D*p j*t/(k:ℝ)^8 = D*t/(k:ℝ)^8*p j by ring]
end GaussianComparison.Limit.Edge
