import Mathlib

/-! Paper VII, Proposition 9.2. Finite error tubes and capture under arbitrary late restoration. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounds for one update centred at x, with proposed next centre y. -/
structure StepTest (f : E → E) (x y : E) (r e q B : ℝ) : Prop where
  radius : 0 ≤ r
  growth : 0 ≤ B
  defect : dist (f x) y ≤ e
  deriv : ‖fderiv ℝ f x‖ ≤ q
  diff : ∀ w ∈ closedBall x r, DifferentiableAt ℝ f w
  localBound : ∀ w ∈ closedBall x r, ‖fderiv ℝ f w - fderiv ℝ f x‖ ≤ B * dist w x

variable {f : E → E} {x y : E} {r e q B : ℝ}

theorem StepTest.lip (h : StepTest f x y r e q B) {u v : E}
    (hu : u ∈ closedBall x r) (hv : v ∈ closedBall x r) :
    dist (f u) (f v) ≤ (q+B*r)*dist u v := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le h.diff _ hv hu
  intro w hw
  have b := (h.localBound w hw).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) h.growth)
  exact (norm_le_norm_sub_add (fderiv ℝ f w) (fderiv ℝ f x)).trans
    ((add_le_add b h.deriv).trans_eq (add_comm _ _))

theorem StepTest.advance (h : StepTest f x y r e q B) {R : ℝ}
    (hR : e + q*r + B*r^2 ≤ R) :
    MapsTo f (closedBall x r) (closedBall y R) := by
  have pos := h.radius
  have hq := (norm_nonneg _).trans h.deriv
  have hb := h.growth
  intro u hu
  apply mem_closedBall.mpr
  have l := (h.lip hu (mem_closedBall_self pos)).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hu) (by positivity))
  exact (dist_triangle _ (f x) _).trans (by linarith [h.defect])

/-- A finite path allows different maps at every update. -/
theorem path_error {maps : ℕ → E → E} {u centers : ℕ → E} {rad err qual curv : ℕ → ℝ}
    {N : ℕ} (init : dist (u 0) (centers 0) ≤ rad 0)
    (exactStep : ∀ i < N, u (i+1) = maps i (u i))
    (tests : ∀ i < N, StepTest (maps i) (centers i) (centers (i+1))
      (rad i) (err i) (qual i) (curv i))
    (bounds : ∀ i < N, err i + qual i*rad i + curv i*(rad i)^2 ≤ rad (i+1)) :
    ∀ i ≤ N, dist (u i) (centers i) ≤ rad i := by
  intro i
  induction i with
  | zero => exact fun _ => init
  | succ i ih =>
    intro hi
    rw [exactStep i hi]
    exact mem_closedBall.mp ((tests i hi).advance (bounds i hi)
      (mem_closedBall.mpr (ih (by omega))))

/-- One fixed point attracts every start in the invariant ball. -/
def Captured (f : E → E) (x : E) (r : ℝ) (z : E) : Prop :=
  z ∈ closedBall x r ∧ f z = z ∧
  (∀ w ∈ closedBall x r, f w = w → w = z) ∧
  ∀ w ∈ closedBall x r, Tendsto (fun n : ℕ => f^[n] w) atTop (𝓝 z)

theorem StepTest.invariant (h : StepTest f x y r e q B)
    (small : dist y x + e ≤ (1-q-B*r)*r) :
    MapsTo f (closedBall x r) (closedBall x r) := by
  intro w hw
  have b := mem_closedBall.mp (h.advance le_rfl hw)
  exact mem_closedBall.mpr ((dist_triangle _ y _).trans (by linarith))

theorem StepTest.capture [CompleteSpace E] (h : StepTest f x y r e q B)
    (gap : q+B*r < 1) (small : dist y x + e ≤ (1-q-B*r)*r) :
    ∃ z, Captured f x r z := by
  have pos := h.radius
  have hq := (norm_nonneg _).trans h.deriv
  have hb := h.growth
  let L : NNReal := ⟨q+B*r,by positivity⟩
  let S := closedBall x r
  have inv := h.invariant small
  have con : ContractingWith L (inv.restrict f S S) := by
    refine ⟨gap,LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    exact h.lip a.property b.property
  have ex (w : E) (hw : w ∈ S) :=
    ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete inv con hw
      (edist_ne_top w (f w))
  obtain ⟨z,hz,fix,_⟩ := ex x (mem_closedBall_self pos)
  have unique (w : E) (hw : w ∈ S) (fw : f w = w) : w = z := by
    have bd := h.lip hw hz
    rw [fw,show f z = z from fix] at bd
    by_contra ne
    exact (mul_lt_of_lt_one_left (dist_pos.mpr ne) gap).not_ge bd
  refine ⟨z,hz,fix,unique,?_⟩
  intro w hw
  obtain ⟨v,hv,fv,t,_⟩ := ex w hw
  rwa [unique v hv fv] at t


/-- The computed tube contains every exact state at its final time, and
a terminal contraction test determines the limit independently of that state. -/
theorem path_capture [CompleteSpace E] {maps : ℕ → E → E} {centers : ℕ → E}
    {rad err qual curv : ℕ → ℝ} {N : ℕ}
    (tests : ∀ i < N, StepTest (maps i) (centers i) (centers (i+1))
      (rad i) (err i) (qual i) (curv i))
    (bounds : ∀ i < N, err i + qual i*rad i + curv i*(rad i)^2 ≤ rad (i+1))
    (enclose : rad N ≤ r) (terminal : StepTest f (centers N) y r e q B)
    (gap : q+B*r < 1) (small : dist y (centers N) + e ≤ (1-q-B*r)*r) :
    ∃ z, Captured f (centers N) r z ∧ ∀ u : ℕ → E,
      dist (u 0) (centers 0) ≤ rad 0 → (∀ i < N, u (i+1) = maps i (u i)) →
      Tendsto (fun n : ℕ => f^[n] (u N)) atTop (𝓝 z) := by
  obtain ⟨z,cap⟩ := terminal.capture gap small
  refine ⟨z,cap,?_⟩
  intro u init recu
  exact cap.2.2.2 _ (mem_closedBall.mpr ((path_error init recu tests bounds N le_rfl).trans enclose))

/-- For late restoration, invariance of the off ball suffices even if the
suppressed map is not contractive. The on run includes the checked prefix. -/
theorem late_restoration [CompleteSpace E] {G : E → E} {centers : ℕ → E}
    {rad err qual curv : ℕ → ℝ} {N : ℕ}
    (off : MapsTo G (closedBall (centers 0) (rad 0)) (closedBall (centers 0) (rad 0)))
    (tests : ∀ i < N, StepTest f (centers i) (centers (i+1))
      (rad i) (err i) (qual i) (curv i))
    (bounds : ∀ i < N, err i + qual i*rad i + curv i*(rad i)^2 ≤ rad (i+1))
    (enclose : rad N ≤ r) (terminal : StepTest f (centers N) y r e q B)
    (gap : q+B*r < 1) (small : dist y (centers N) + e ≤ (1-q-B*r)*r) :
    ∃ z, Captured f (centers N) r z ∧ ∀ w ∈ closedBall (centers 0) (rad 0), ∀ K : ℕ,
      Tendsto (fun n : ℕ => f^[n] (G^[K] w)) atTop (𝓝 z) := by
  obtain ⟨z,cap,lim⟩ := path_capture (maps := fun _ => f) tests bounds enclose terminal gap small
  refine ⟨z,cap,?_⟩
  intro w hw K
  apply (tendsto_add_atTop_iff_nat N).mp
  simp only [Function.iterate_add_apply]
  exact lim (fun i => f^[i] (G^[K] w)) (mem_closedBall.mp (off.iterate K hw))
    (fun i _ => Function.iterate_succ_apply' _ i _)


open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The same ranking test applies to arbitrary comparison vectors. -/
theorem ranking {u v z w : V} {R : ℝ}
    (hw : w ∈ closedBall z R)
    (gap : max ‖u+v‖ ‖u-v‖ * R < |⟪u,z⟫_ℝ| - |⟪v,z⟫_ℝ|) :
    |⟪v,w⟫_ℝ| < |⟪u,w⟫_ℝ| := by
  have hd := mem_closedBall.mp hw
  rw [dist_eq_norm] at hd
  have add := (abs_real_inner_le_norm (u+v) (w-z)).trans
    (mul_le_mul (le_max_left _ ‖u-v‖) hd (norm_nonneg _) (by positivity))
  have sub := (abs_real_inner_le_norm (u-v) (w-z)).trans
    (mul_le_mul (le_max_right ‖u+v‖ _) hd (norm_nonneg _) (by positivity))
  rw [inner_add_left] at add
  rw [inner_sub_left] at sub
  have joint : |⟪u,w-z⟫_ℝ| + |⟪v,w-z⟫_ℝ| ≤ max ‖u+v‖ ‖u-v‖ * R := by
    rw [abs_le] at add sub
    rcases abs_cases ⟪u,w-z⟫_ℝ with p|p <;> rcases abs_cases ⟪v,w-z⟫_ℝ with q|q <;>
      rw [p.1,q.1] <;> linarith only [add,sub]
  rw [inner_sub_right,inner_sub_right] at joint
  linarith only [joint,gap, (abs_le.mp (abs_abs_sub_abs_le_abs_sub ⟪u,w⟫_ℝ ⟪u,z⟫_ℝ)).1,
    (abs_le.mp (abs_abs_sub_abs_le_abs_sub ⟪v,w⟫_ℝ ⟪v,z⟫_ℝ)).2]

theorem orthogonal_ranking {u v z w : V} {R : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hp : ⟪u,v⟫_ℝ = 0)
    (hw : w ∈ closedBall z R)
    (gap : Real.sqrt 2 * R < |⟪u,z⟫_ℝ| - |⟪v,z⟫_ℝ|) :
    |⟪v,w⟫_ℝ| < |⟪u,w⟫_ℝ| := by
  apply ranking hw
  have add : ‖u+v‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (u+v)), norm_add_sq_real,hu,hv,hp]
    norm_num
  have sub : ‖u-v‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (u-v)), norm_sub_sq_real,hu,hv,hp]
    norm_num
  rwa [add,sub,max_self]

end
end GaussianComparison.Attention.Shortcut
