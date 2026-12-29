import GaussianComparison.Attention.ShortcutDelayUniform
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric Set
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n K T N : ℕ} {X : Fin n → Example E} {u v h : E} {r : ℝ}

/-- True denotes semantic dominance. -/
def ranked (u v : E) (s : Bool) (z : E) :=
  if s then |⟪u,z⟫_ℝ| < |⟪v,z⟫_ℝ| else |⟪v,z⟫_ℝ| < |⟪u,z⟫_ℝ|

def rankGap (u v : E) (s : Bool) (x : E) (R : ℝ) :=
  if s then 2*R < |⟪v,x⟫_ℝ|-|⟪u,x⟫_ℝ| else 2*R < |⟪u,x⟫_ℝ|-|⟪v,x⟫_ℝ|

theorem rankGap.sound {s : Bool} {x z : E} {R : ℝ}
    (hg : rankGap u v s x R) (ha : Axes u v) (hz : z ∈ closedBall x R) :
    ranked u v s z := by
  have hr := (dist_nonneg (x := z) (y := x)).trans (mem_closedBall.mp hz)
  have hs := mul_le_mul_of_nonneg_right (show Real.sqrt 2 ≤ 2 by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) hr
  cases s
  · exact orthogonal_ranking ha.unitU ha.unitV ha.orth hz (hs.trans_lt hg)
  · exact orthogonal_ranking ha.unitV ha.unitU (by rw [real_inner_comm,ha.orth]) hz (hs.trans_lt hg)

structure BallTrace (E : Type*) where
  center : ℕ → E
  rad : ℕ → ℝ
  err : ℕ → ℝ
  qual : ℕ → ℝ
  curv : ℕ → ℝ

def BallTrace.Valid (b : BallTrace E) (D : ℕ → E → E) (N : ℕ) :=
  ∀ i < N, StepTest (D i) (b.center i) (b.center (i+1)) (b.rad i) (b.err i)
    (b.qual i) (b.curv i) ∧ b.err i + b.qual i*b.rad i + b.curv i*b.rad i^2 ≤ b.rad (i+1)

def BallTrace.Hit (b : BallTrace E) (u v : E) (s : Bool) (T : ℕ) :=
  0.1 + b.rad T < ‖b.center T‖ ∧ rankGap u v s (b.center T) (b.rad T) ∧
    ∀ j < T, ‖b.center j‖ + b.rad j < 0.1

variable {b : BallTrace E} {D : ℕ → E → E} {w : ℕ → E} {s : Bool}

theorem BallTrace.Valid.track (hb : b.Valid D N)
    (hi : w 0 ∈ closedBall (b.center 0) (b.rad 0))
    (hw : ∀ i < N, w (i+1) = D i (w i)) :
    ∀ i ≤ N, w i ∈ closedBall (b.center i) (b.rad i) :=
  path_error hi hw (fun i h => (hb i h).1) (fun i h => (hb i h).2)

theorem BallTrace.Hit.sound (ht : b.Hit u v s T) (ha : Axes u v)
    (hw : ∀ i ≤ T, w i ∈ closedBall (b.center i) (b.rad i)) :
    ReachesRadius (fun i => ‖w i‖) 0.1 T ∧ ranked u v s (w T) := by
  refine ⟨⟨?_,?_⟩,ht.2.1.sound ha (hw T le_rfl)⟩
  · have h := mem_closedBall.mp (hw T le_rfl)
    rw [dist_comm,dist_eq_norm] at h
    linarith [norm_le_norm_sub_add (b.center T) (w T),ht.1]
  · intro i hi
    have h := mem_closedBall.mp (hw i hi.le)
    rw [dist_eq_norm] at h
    linarith [norm_le_norm_sub_add (w i) (b.center i),ht.2.2 i hi]

structure EndCheck (F : E → E) (x y : E) (R e q B : ℝ) : Prop where
  pos : 0 < R
  step : StepTest F x y R e q B
  slope : q < 1
  curve : B*R ≤ (1-q)/2
  move : 1.01*(dist y x+e) < 0.5*(1-q)*R

variable {F : E → E} {x y : E} {R e q B : ℝ}

theorem EndCheck.trap (hc : EndCheck F x y R e q B) : GateTrap F x R := by
  have hq := hc.slope
  have hr := hc.pos
  have hB := hc.step.growth
  have hq' := (norm_nonneg _).trans hc.step.deriv
  have hg : q+B*R < 1 := by linarith [hc.curve]
  have hs : dist y x+e < (1-q-B*R)*R := by
    linarith [hc.move,mul_le_mul_of_nonneg_right hc.curve hr.le,
      mul_pos (sub_pos.mpr hq) hr]
  refine ⟨hr,hc.step.invariant hs.le,⟨⟨q+B*R,by positivity⟩,?_,?_⟩⟩
  · exact_mod_cast hg
  · exact LipschitzOnWith.of_dist_le_mul (fun _ hu _ hv => hc.step.lip hu hv)

def BallTrace.Finish (b : BallTrace E) (N : ℕ) (F : E → E) (u v : E) (s : Bool) :=
  ∃ y R e q B, EndCheck F (b.center N) y R e q B ∧ b.rad N ≤ R ∧ rankGap u v s (b.center N) R

def RankedLimit (F : E → E) (u v : E) (s : Bool) (w : ℕ → E) :=
  ∃ z, F z = z ∧ ranked u v s z ∧ Tendsto w atTop (𝓝 z) ∧
    ∀ᶠ y in 𝓝 z, Tendsto (fun j : ℕ => F^[j] y) atTop (𝓝 z)

theorem EndCheck.interior (hc : EndCheck F x y R e q B)
    {z : E} (hz : z ∈ closedBall x R) (hf : F z = z) : z ∈ ball x R := by
  have hh := mem_closedBall.mp (hc.step.advance le_rfl hz)
  rw [hf] at hh
  apply mem_ball.mpr
  have hr := hc.pos
  linarith [dist_triangle z y x,hc.move,mul_le_mul_of_nonneg_right hc.curve hr.le,
    mul_pos (sub_pos.mpr hc.slope) hr]

theorem BallTrace.Finish.sound [CompleteSpace E] (hc : b.Finish N F u v s)
    (ha : Axes u v) (hw : w N ∈ closedBall (b.center N) (b.rad N))
    (hs : ∀ i ≥ N, w (i+1) = F (w i)) : RankedLimit F u v s w := by
  obtain ⟨y,R,e,q,B,hc,hr,hg⟩ := hc
  obtain ⟨z,hz,hf,_,ht⟩ := hc.step.capture (by linarith [hc.slope,hc.curve]) (by
    linarith [hc.move,mul_le_mul_of_nonneg_right hc.curve hc.pos.le,
      mul_pos (sub_pos.mpr hc.slope) hc.pos])
  refine ⟨z,hf,hg.sound ha hz,?_,?_⟩
  · have he (j : ℕ) : w (j+N) = F^[j] (w N) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.succ_add,hs _ (by omega),ih,Function.iterate_succ_apply']
    apply (tendsto_add_atTop_iff_nat N).mp
    simp_rw [he]
    exact ht _ (closedBall_subset_closedBall hr hw)
  · filter_upwards [isOpen_ball.mem_nhds (hc.interior hz hf)] with a ha'
    exact ht a (ball_subset_closedBall ha')
end
end GaussianComparison.Attention.Shortcut
