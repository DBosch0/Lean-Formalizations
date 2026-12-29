import GaussianComparison.Limit.EdgeFixed
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

open FiniteRank

theorem grid_bound {B D : ℝ} (hb : 1 ≤ B) (hd : 8*B ≤ D) (hn : p ≤ n)
    (ha : 0 < aspect n p) (hl : 1 ≤ B*(aspect n p)^2)
    (hu : (aspect n p)^2+2*aspect n p+2 ≤ B) (k : ℕ) :
    (Xlaw n p).real (cell D n p k) ≤ ((8*B)^2+loss B)/(k:ℝ)^2 := by
  have hb' : 0 < B := by linarith
  have hL : 0 ≤ loss B := by unfold loss penalty; positivity
  by_cases hk : 1 ≤ (k:ℝ)
  case neg =>
    rw [show cell D n p k = ∅ by ext; simp [cell,hk],measureReal_empty]
    positivity
  by_cases hp : (k:ℝ)^48 ≤ p
  case neg =>
    rw [show cell D n p k = ∅ by ext; simp [cell,hp],measureReal_empty]
    positivity
  by_cases hkb : 8*B ≤ (k:ℝ)
  case neg =>
    refine measureReal_le_one.trans ((one_le_div (by positivity)).mpr ?_)
    exact (pow_le_pow_left₀ (by positivity) (le_of_not_ge hkb) 2).trans (by linarith)
  have hp0 : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have w : Window (aspect n p) B (p:ℝ)⁻¹ (1/(k:ℝ)^10) := by
    refine ⟨ha,hb,hl,hu,by positivity,by positivity,?_,?_,?_⟩
    · rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hk)
    · rw [div_pow,one_pow,← pow_mul,one_div]
      exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hk (by decide : 10*4≤48)).trans hp)
    · have hh : 16*B ≤ (k:ℝ)^20 := by
        nlinarith [pow_le_pow_right₀ hk (by decide : 2≤20),sq_nonneg ((k:ℝ)-4)]
      rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
      rw [show 10*2 = (20:ℕ) by decide]
      linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (aspect n p))]
  exact (cell_prob w hn (by linarith) hkb hd hp).trans
    (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _))

theorem uniform_cells {α : ℝ} {n p : ℕ → ℕ} (ha : 1 < α) (hs : Sizes α n p) :
    ∃ D ≥ (1:ℝ), ProbTo0 (fun j => Xlaw (n j) (p j))
      (fun j => ⋃ k ∈ Finset.range (p j+1), cell D (n j) (p j) k) := by
  let a := √α-1
  have ha0 : 0 < a := by
    have := sqrt_lt_sqrt zero_le_one ha
    rw [sqrt_one] at this
    exact sub_pos.mpr this
  let B := 1/a^2 + (a^2+2*a+2)+1
  have hb : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hl : 1 < B*a^2 := (div_lt_iff₀ (by positivity)).mp (by unfold B; nlinarith)
  have hu : a^2+2*a+2 < B := by unfold B; linarith [show 0 < 1/a^2 by positivity]
  obtain ⟨C,hc,hm⟩ := mp_grid ha
  let D := max (8*B) (2^20*C)
  have hd : 8*B ≤ D := le_max_left _ _
  refine ⟨D,by linarith,?_⟩
  let f := fun j k => (Xlaw (n j) (p j)).real (cell D (n j) (p j) k)
  let M := (8*B)^2+loss B
  have hsumm : Summable (fun k : ℕ => M/(k:ℝ)^2) := by
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left M)
  have ht : Tendsto (fun j => aspect (n j) (p j)) atTop (𝓝 a) := hs.ratio.sqrt.sub_const 1
  have hdom : ∀ᶠ j in atTop, ∀ k, ‖f j k‖ ≤ M/(k:ℝ)^2 := by
    filter_upwards [ht.eventually (lt_mem_nhds ha0),hs.ratio.eventually (lt_mem_nhds ha),
      ((ht.pow 2).const_mul B).eventually (lt_mem_nhds hl),
      (((ht.pow 2).add (ht.const_mul 2)).add_const 2).eventually (gt_mem_nhds hu)]
      with j hj hr hlow hup k
    have hh := (lt_div_iff₀ (by exact_mod_cast (hs.pos j).2 : (0:ℝ)<p j)).mp hr
    rw [one_mul] at hh
    have hn : p j ≤ n j := by exact_mod_cast hh.le
    let : NeZero (p j) := ⟨(hs.pos j).2.ne'⟩
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact grid_bound hb hd hn hj hlow.le hup.le k
  have hlim := tendsto_tsum_of_dominated_convergence (f:=f) (g:=fun _ => (0:ℝ))
    hsumm (fixed_cell ha hs hc (le_max_right _ _) hm) hdom
  rw [tsum_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [hdom] with j hj
  exact (measureReal_biUnion_finset_le _ _).trans
    ((Summable.of_norm_bounded hsumm hj).sum_le_tsum _ (fun _ _ => measureReal_nonneg))

/-- Direct uniform counting at the random Gaussian Wishart minimum. -/
theorem gaussian_sparse {α : ℝ} {n p : ℕ → ℕ} (ha : 1 < α) (hs : Sizes α n p) :
    SparseEdge α n p := by
  obtain ⟨D,hd,hU⟩ := uniform_cells ha hs
  have ha0 : 0 < α := by linarith
  have hb : 0 < big D := by unfold big; positivity
  refine ⟨big D*α^2,by positivity,probTo0_of_subset ?_ hU⟩
  filter_upwards with j
  let : NeZero (p j) := ⟨(hs.pos j).2.ne'⟩
  rintro X ⟨i,hi,hbad⟩
  by_contra hx
  apply hbad
  intro t ht
  have h := sparse_grid hd X hx i (fun k => (div_le_div_iff_of_pos_right ha0).mp (hi k))
    (t*α) (by positivity)
  have he : neighbours (dW α X) i t = neighbours (Ridge.eig X) i (t*α) := by
    ext k
    simp [neighbours,dW,← sub_div,div_le_iff₀ ha0]
  rw [he]
  refine h.trans ?_
  calc
    _ = (big D*p j)^5*t^6*α^6 := by ring
    _ ≤ (big D*p j)^5*t^6*α^10 := by gcongr; exact ha.le; decide
    _ = _ := by ring

theorem gaussian_inputs {α : ℝ} {n p : ℕ → ℕ} (ha : 1 < α) (hs : Sizes α n p) :
    EdgeGap α n p ∧ EdgeStieltjes α n p :=
  (gaussian_sparse ha hs).inputs ha hs

end GaussianComparison.Limit.Edge
