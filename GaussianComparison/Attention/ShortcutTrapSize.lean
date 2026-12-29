import GaussianComparison.Attention.ShortcutForbidden
namespace GaussianComparison.Attention.Shortcut
open Real Module Filter Topology Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w x : E} {r R : ℝ}

omit [InnerProductSpace ℝ E] in
theorem GateTrap.radius_bound {D : E → E} {d : ℝ} (h : GateTrap D x R)
    (hd : RoughBalls D d) (hp : 0 < d) :
    R < 100000000*(1+‖x‖)/√d := by
  obtain ⟨L,hl,hL⟩ := h.lip
  apply hd.small hp
  intro a b ha hb
  have he := hL.dist_le_mul b (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hb.le))
    a (mem_closedBall.mpr (by rw [dist_eq_norm]; exact ha.le))
  simp only [dist_eq_norm] at he
  exact he.trans (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hl.le))

structure TrapSize (D : E → E) (x : E) (R N : ℝ) : Prop where
  centre : ‖x‖ ≤ 51
  radius : R*√N ≤ 5200000000
  points : ∀ w ∈ closedBall x R, ‖w‖ ≤ 52 ∧ ‖D w-w‖*√N ≤ 10400000000

variable [FiniteDimensional ℝ E]

theorem SparseDesign.trap_size (h : SparseDesign X u) (ht : ∀ i, teacherPair (X i))
    (hn : 10^24 ≤ (n:ℝ)) (hr : 0.002 ≤ r) (hg : GateTrap (update X r u) x R) :
    TrapSize (update X r u) x R n := by
  have hp : (0:ℝ) < n := by linarith
  have : NeZero n := ⟨by exact_mod_cast hp.ne'⟩
  obtain ⟨y,hy,hf,_⟩ := trap_limit hg (mem_closedBall_self hg.radius.le)
  have hi := fixed_radius ht (K := 1) (fun i => (h.bounded i).2.2.2) hf
  have hy' : ‖y‖ ≤ 50 := by nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg ‖y‖)]
  have hd : RoughBalls (update X r u) n :=
    fun _ _ h' => h.toRoughDesign.expand (by exact_mod_cast hp) (by linarith) h'
  have hh := (lt_div_iff₀ (by positivity)).mp (hg.radius_bound hd hp)
  have hs : (10:ℝ)^12 ≤ √(n:ℝ) := le_sqrt_of_sq_le (by linarith)
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hy
  have hx : ‖x‖ ≤ 50+R := by linarith [norm_sub_norm_le x y]
  have hR : R ≤ 1 := by
    linarith only [hx,hh,mul_le_mul_of_nonneg_left hs hg.radius.le]
  refine ⟨by linarith,by linarith,?_⟩
  intro w hw
  have hs' := dist_triangle_right (update X r u w) w x
  have ha := mem_closedBall.mp (hg.inv hw)
  have hb := mem_closedBall.mp hw
  rw [dist_eq_norm] at hb ha
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at hs'
  have hc : ‖update X r u w-w‖ ≤ 2*R := by linarith
  exact ⟨by linarith [norm_sub_norm_le w x],by
    linarith only [hh,hx,hR,mul_le_mul_of_nonneg_right hc (sqrt_nonneg (n:ℝ))]⟩

theorem SparseDesign.trap_excludes (h : SparseDesign X u) (ht : ∀ i, teacherPair (X i))
    (hn : 10^24 ≤ (n:ℝ)) (hr : 0.002 ≤ r) (hr' : r ≤ 1)
    (hg : GateTrap (update X r u) x R) (hw : w ∈ closedBall x R) :
    Excludes X u w (blockCap 52 1) :=
  h.excludes (r := r) (abs_le.mpr (by constructor <;> linarith))
    ((h.trap_size ht hn hr hg).points w hw).1 (trap_derivative hg (smooth_gate _ _ _) hw).le


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ}

theorem gaussian_traps (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α)
    (hu : α ≤ 4) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (v : ∀ d, F d) :
    ∀ᶠ s in trainingFilter F N,
      let X := sampleDesign (v s.1) s.1 s.2
      let r := 0.01/((N s.1:ℝ)/s.1)
      ∀ (u x : F s.1) (R : ℝ), ‖u‖ ≤ 1 → GateTrap (update X r u) x R →
        TrapSize (update X r u) x R (N s.1) ∧
          ∀ w ∈ closedBall x R, Excludes X u w (blockCap 52 1) := by
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have hn := positive_sample_limit (by linarith : 0 < α) hN
  filter_upwards [gaussian_sparse hd ha hu hN v,
    ((tendsto_natCast_atTop_atTop.comp hn).comp hi).eventually (eventually_ge_atTop ((10:ℝ)^24)),
    hi.eventually (hN.eventually (lt_mem_nhds (by linarith : 3 < α))),
    hi.eventually (hN.eventually (gt_mem_nhds (by linarith : α < 5)))] with s hs hp hlo hhi
  intro X r u x R hu' ht
  have hr : 0.002 ≤ r := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hr' : r ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hx : ∀ i, teacherPair (X i) := design_teacher _ (by positivity) _
  exact ⟨(hs _ hu').trap_size hx hp hr ht,fun _ hw => (hs _ hu').trap_excludes hx hp hr hr' ht hw⟩

end
end GaussianComparison.Attention.Shortcut
