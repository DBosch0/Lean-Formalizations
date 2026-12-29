import GaussianComparison.Attention.ShortcutTrapSize
import GaussianComparison.Attention.ShortcutLogRatio
namespace GaussianComparison.Attention.Shortcut
open Real Metric Finset
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v h : E} {C δ d m : ℝ} {w : ℕ → E} {t : ℕ}

def historySpace (v : E) (w : ℕ → E) (t : ℕ) :=
  Submodule.span ℝ (insert v (w '' Set.Iio t))

def novelty (v : E) (w : ℕ → E) (t : ℕ) :=
  infDist (w t) (historySpace v w t : Set E)

def runRadius (w : ℕ → E) (t : ℕ) :=
  1+(range (t+1)).sup' (by simp) (fun i => ‖w i‖)

def radiusSum (w : ℕ → E) (t : ℕ) :=
  ∑ i ∈ range t, runRadius w i ^ 2

def FreshSteps (v : E) (w : ℕ → E) (C δ d : ℝ) :=
  ∀ t : ℕ, (t:ℝ) ≤ δ*d → runRadius w t ≤ log d →
    novelty v w t * exp (-C*runRadius w t^2) ≤ novelty v w (t+1)

omit [InnerProductSpace ℝ E] in
theorem radius_iff {B : ℝ} : runRadius w t ≤ 1+B ↔ ∀ j ≤ t, ‖w j‖ ≤ B := by
  unfold runRadius
  rw [add_le_add_iff_left]
  constructor
  · intro h j hj
    exact (le_sup' (fun i => ‖w i‖) (mem_range.mpr (Nat.lt_succ_of_le hj))).trans h
  · intro h
    exact sup'_le _ _ fun j hj => h j (Nat.le_of_lt_succ (mem_range.mp hj))

omit [InnerProductSpace ℝ E] in
theorem radius_mono (w : ℕ → E) : Monotone (runRadius w) := by
  intro i j hij
  unfold runRadius
  exact add_le_add le_rfl (sup'_le _ _ fun k hk =>
    le_sup' (fun i => ‖w i‖) (range_mono (Nat.succ_le_succ hij) hk))

theorem novelty_step (v : E) (w : ℕ → E) (t : ℕ) :
    novelty v w (t+1) ≤ ‖w (t+1)-w t‖ := by
  rw [← dist_eq_norm]
  apply infDist_le_dist_of_mem
  exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨t,Nat.lt_succ_self _,rfl⟩)

theorem novelty_initial (ha : Axes u v) {a : ℝ} (hm : ⟪u,h⟫_ℝ = m)
    (hw : w 0 = a • h) : a*m ≤ novelty v w 0 := by
  unfold novelty historySpace
  simp only [show Set.Iio (0:ℕ) = ∅ by ext; simp,Set.image_empty,insert_empty_eq,hw]
  apply (le_infDist ⟨0,Submodule.zero_mem _⟩).mpr
  intro y hy
  change y ∈ Submodule.span ℝ ({v} : Set E) at hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [dist_eq_norm]
  have hi := real_inner_le_norm u (a • h-c • v)
  simpa [inner_sub_right,real_inner_smul_right,ha.unitU,ha.orth,hm] using hi

theorem FreshSteps.accumulate (hf : FreshSteps v w C δ d)
    (ht : (t:ℝ) ≤ δ*d) (hr : runRadius w t ≤ log d) :
    novelty v w 0*exp (-C*radiusSum w (t+1)) ≤ novelty v w (t+1) := by
  induction t with
  | zero => simpa [radiusSum] using hf 0 ht hr
  | succ t ih =>
    have h := ih (le_trans (by simp) ht) ((radius_mono w (Nat.le_succ t)).trans hr)
    unfold radiusSum
    rw [sum_range_succ,mul_add,exp_add,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans (hf _ ht hr)

end
end GaussianComparison.Attention.Shortcut
