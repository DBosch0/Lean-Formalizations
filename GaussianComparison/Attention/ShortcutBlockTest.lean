import GaussianComparison.Attention.ShortcutSparseLift
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w z : E} {r Q : ℝ}

def fieldBlock (k t s x y a b : ℝ) :=
  k/2*(fieldCurve t x (x-y) a (a-b)+fieldCurve s y (y-x) b (b-a))

def blockTest (Y : Example E) (u w : E) :=
  fieldBlock Y.k Y.t Y.s ⟪Y.x+u,w⟫_ℝ ⟪Y.y-u,w⟫_ℝ

theorem pair_as_block (Y : Example E) (u w z : E) :
    pairCurve Y u w z = blockTest Y u w ⟪Y.x+u,z⟫_ℝ ⟪Y.y-u,z⟫_ℝ := by
  have hi : Y.p+2 • u = Y.x+u-(Y.y-u) := by unfold Example.p; rw [two_smul]; abel
  simp only [pairCurve,blockTest,fieldBlock,row_curve,hi,neg_sub,inner_sub_left]

private theorem compose_line {f : E → E} {A : E →L[ℝ] E} {g : ℝ → E}
    (hf : HasFDerivAt f A (g 0)) (hg : HasDerivAt g z 0) (l : E →L[ℝ] ℝ) :
    HasDerivAt (l ∘ f ∘ g) (l (A z)) 0 :=
  l.hasFDerivAt.comp_hasDerivAt 0 (hf.comp_hasDerivAt 0 hg)

theorem gate_line_derivative {f : E → E} {A : E →L[ℝ] E} (hf : HasFDerivAt f A w) (z : E) :
    HasDerivAt (fun t : ℝ => ⟪f (w+t • z),z⟫_ℝ) ⟪A z,z⟫_ℝ 0 := by
  have h : HasDerivAt (fun a : ℝ => w+a • z) z 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add w
  have hd : HasFDerivAt f A (w+(0:ℝ) • z) := by simpa using hf
  simp only [real_inner_comm z]
  exact compose_line hd h (innerSL ℝ z)

theorem line_fderiv (X : Fin n → Example E) (r : ℝ) (u w z : E) :
    stepCurve X r u w z = ⟪fderiv ℝ (update X r u) w z,z⟫_ℝ := by
  have hd := gate_line_derivative ((smooth_gate X r u).differentiable (by simp) w).hasFDerivAt z
  simpa only [zero_smul,add_zero] using (update_line X r u w z 0).unique hd

theorem total_curve_bound (hn : 0 < n) (hr : |1-2*r| ≤ 1)
    (hq : ‖fderiv ℝ (update X r u) w‖ ≤ Q) (z : E) :
    |∑ i, pairCurve (X i) u w z| ≤ (1+Q)/2*(n*‖z‖^2) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hj := (abs_real_inner_le_norm (fderiv ℝ (update X r u) w z) z).trans
    (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ z).trans
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _))) (norm_nonneg _))
  rw [← line_fderiv,stepCurve,abs_le] at hj
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hp)
  rw [← abs_of_pos (inv_pos.mpr hp),← abs_mul,abs_of_pos (inv_pos.mpr hp),
    show (n:ℝ)⁻¹*((1+Q)/2*(n*‖z‖^2)) = (1+Q)/2*‖z‖^2 by field_simp]
  rw [abs_le]
  constructor <;> linarith only [hj,mul_le_mul_of_nonneg_right (abs_le.mp hr).1 (sq_nonneg ‖z‖),
    mul_le_mul_of_nonneg_right (abs_le.mp hr).2 (sq_nonneg ‖z‖)]

variable [FiniteDimensional ℝ E]

def energyCap (R : ℝ) := 200000000000*(1+R^2)
def blockCap (R Q : ℝ) := 400*((1+Q)/2+10*(16*energyCap R+2))

theorem SparseDesign.high_set (h : SparseDesign X u) (w : E) (i : Fin n) :
    ∃ s : Finset (Fin n), i ∈ s ∧ (s.card:ℝ) ≤ 0.0000000001*n ∧
      ∀ j ∉ s, pairFieldsSq (X j) u w ≤ energyCap ‖w‖ := by
  classical
  let s := univ.filter fun j => energyCap ‖w‖ < pairFieldsSq (X j) u w
  have hi : (s.card:ℝ)*energyCap ‖w‖ ≤ 10*n*‖w‖^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum fun j hj => (mem_filter.mp hj).2.le).trans
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun _ _ _ => by unfold pairFieldsSq; positivity)).trans (h.stack w)
  refine ⟨insert i s,mem_insert_self _ _,?_,?_⟩
  · have hp : 0 < energyCap ‖w‖ := by unfold energyCap; positivity
    have hh : (s.card:ℝ) ≤ 0.00000000005*n := by
      apply le_of_mul_le_mul_right _ hp
      unfold energyCap at *
      linarith [h.many]
    have ht : ((insert i s).card:ℝ) ≤ s.card+1 := by exact_mod_cast card_insert_le i s
    linarith [h.many]
  · intro j hj
    exact le_of_not_gt fun hh => hj (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hh⟩))


theorem SparseDesign.block_control (h : SparseDesign X u) (hr : |1-2*r| ≤ 1)
    (hq : ‖fderiv ℝ (update X r u) w‖ ≤ Q) (i : Fin n) (a b : ℝ) :
    |blockTest (X i) u w a b| ≤ blockCap ‖w‖ Q*(a^2+b^2) := by
  obtain ⟨s,hi,hs,hc⟩ := h.high_set w i
  obtain ⟨z,hx,hy,hz,he⟩ := h.isolate hi hs a b
  let M := 16*energyCap ‖w‖+2
  have hp : 0 ≤ M := by unfold M energyCap; positivity
  have hh (j : Fin n) (hj : j ∈ univ.erase i) :
      |pairCurve (X j) u w z| ≤ M*pairFieldsSq (X j) u z := by
    by_cases hj' : j ∈ s
    · obtain ⟨h₁,h₂⟩ := he j hj' (mem_erase.mp hj).1
      rw [pair_as_block,h₁,h₂]
      simp [blockTest,fieldBlock,fieldCurve,pairFieldsSq,h₁,h₂]
    obtain ⟨ht,hs',hk,hk'⟩ := h.bounded j
    apply (pair_curve_bound _ _ _ _ ht hs' (abs_le.mpr ⟨by linarith,hk'⟩)).trans
    exact mul_le_mul_of_nonneg_right (by unfold M; linarith [hc j hj'])
      (by unfold pairFieldsSq; positivity)
  have hh' : |∑ j ∈ univ.erase i, pairCurve (X j) u w z| ≤ M*(10*n*‖z‖^2) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum hh).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
      (fun j _ _ => by unfold pairFieldsSq; positivity)).trans (h.stack z)) hp
  have ht := total_curve_bound (Nat.zero_lt_of_lt i.isLt) hr hq z
  rw [← add_sum_erase _ _ (mem_univ i),pair_as_block,hx,hy] at ht
  have hQ : 0 ≤ Q := (norm_nonneg _).trans hq
  change _ ≤ 400*((1+Q)/2+10*M)*(a^2+b^2)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp hh',
    mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (1+Q)/2+10*M)]

end
end GaussianComparison.Attention.Shortcut
