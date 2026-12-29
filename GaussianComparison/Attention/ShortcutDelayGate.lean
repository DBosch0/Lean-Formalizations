import GaussianComparison.Attention.ShortcutDelayDistance
namespace GaussianComparison.Attention.Shortcut
open Real Metric Finset
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v h : E} {C δ d m r N : ℝ} {w : ℕ → E} {t n : ℕ} {X : Fin n → Example E}

def FollowsGates (X : Fin n → Example E) (r : ℝ) (u h : E) (w : ℕ → E) :=
  w 0 = h ∧ ∀ i, ∃ g, (g = 0 ∨ g = u) ∧ w (i+1) = update X r g (w i)

def AllFresh (X : Fin n → Example E) (u v h : E) (r C δ d : ℝ) :=
  ∀ w, FollowsGates X r u h w → ∀ t : ℕ, (t:ℝ) ≤ δ*d → runRadius w t ≤ log d →
    ∀ g, g = 0 ∨ g = u → novelty v w t * exp (-C*runRadius w t^2) ≤
      infDist (update X r g (w t)) (historySpace v w (t+1) : Set E)

theorem switch_follows (X : Fin n → Example E) (r : ℝ) (u h : E) (K : ℕ) :
    FollowsGates X r u h (switchRun X r u h K) := by
  refine ⟨rfl,fun i => ⟨switchGate u K i,?_,by rw [switchRun]⟩⟩
  unfold switchGate
  split <;> simp

theorem AllFresh.follows (hf : AllFresh X u v h r C δ d)
    (hw : FollowsGates X r u h w) : FreshSteps v w C δ d := by
  intro i hi hr
  obtain ⟨g,hg,he⟩ := hw.2 i
  unfold novelty
  rw [he]
  exact hf w hw i hi hr g hg

theorem AllFresh.displacement (hf : AllFresh X u v h r C δ d)
    (hw : FollowsGates X r u h w) (ht : (t:ℝ) ≤ δ*d) (hr : runRadius w t ≤ log d)
    {g : E} (hg : g = 0 ∨ g = u) :
    novelty v w 0*exp (-C*radiusSum w (t+1)) ≤ ‖update X r g (w t)-w t‖ := by
  have hh : novelty v w 0*exp (-C*radiusSum w t) ≤ novelty v w t := by
    cases t with
    | zero => simp [radiusSum]
    | succ j =>
      exact (hf.follows hw).accumulate (t := j) (le_trans (by simp) ht)
        ((radius_mono w (Nat.le_succ j)).trans hr)
  unfold radiusSum
  rw [sum_range_succ,mul_add,exp_add,← mul_assoc,← dist_eq_norm]
  apply le_trans (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
  apply le_trans (hf w hw t ht hr g hg)
  apply infDist_le_dist_of_mem
  exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨t,Nat.lt_succ_self _,rfl⟩)

def OutsideTraps (X : Fin n → Example E) (u : E) (r : ℝ) (y : E) :=
  ∀ g, g = 0 ∨ g = u → ∀ x R, GateTrap (update X r g) x R → y ∉ closedBall x R

theorem AllFresh.outside (hf : AllFresh X u v h r C δ d)
    (hw : FollowsGates X r u h w) (ht : (t:ℝ) ≤ δ*d) (hr : runRadius w t ≤ log d)
    (hs : ∀ g, g = 0 ∨ g = u → ∀ x R, GateTrap (update X r g) x R →
      TrapSize (update X r g) x R N)
    (hb : 10400000000 < novelty v w 0*exp (-C*radiusSum w (t+1))*√N) :
    OutsideTraps X u r (w t) := by
  intro g hg x R hx hy
  exact (not_lt_of_ge ((hs g hg x R hx).points _ hy).2)
    (hb.trans_le (mul_le_mul_of_nonneg_right (hf.displacement hw ht hr hg) (sqrt_nonneg _)))


omit [InnerProductSpace ℝ E] in
theorem radiusSum_controls (w : ℕ → E) (t : ℕ) :
    (t:ℝ) ≤ radiusSum w (t+1) ∧ runRadius w t ≤ radiusSum w (t+1) := by
  have h (i : ℕ) : 1 ≤ runRadius w i := by
    unfold runRadius
    exact le_add_of_nonneg_right ((norm_nonneg _).trans
      (le_sup' (fun j => ‖w j‖) (mem_range.mpr (Nat.zero_lt_succ i))))
  unfold radiusSum
  rw [sum_range_succ]
  have hh : (t:ℝ) ≤ ∑ i ∈ range t, runRadius w i^2 := by
    simpa using sum_le_sum (s := range t) (fun i _ => show (1:ℝ) ≤ runRadius w i^2 by
      nlinarith [h i])
  constructor <;> nlinarith [h t,Nat.cast_nonneg (α := ℝ) t]

end
end GaussianComparison.Attention.Shortcut
