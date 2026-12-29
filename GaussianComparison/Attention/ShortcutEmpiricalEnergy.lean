import GaussianComparison.Attention.ShortcutLogitLoss

/-! Paper VII, Theorem 10.4. Deterministic energy estimate for the exact update. -/
namespace GaussianComparison.Attention.Shortcut
open Real
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def pairFieldsSq (X : Example E) (u v : E) :=
  ⟪X.x+u,v⟫_ℝ^2 + ⟪X.y-u,v⟫_ℝ^2

def pairChange (cost : ℝ → ℝ) (X : Example E) (u w v : E) :=
  X.k * (cost (logit (X.x+u) (X.p+2 • u) (w+v)-logit (X.x+u) (X.p+2 • u) w) +
    cost (logit (X.y-u) (-(X.p+2 • u)) (w+v)-logit (X.y-u) (-(X.p+2 • u)) w))

def validPair (X : Example E) : Prop :=
  (0 ≤ X.k ∧ X.k ≤ 0.501) ∧ ∃ r s, X.t = deviationAt (r*(r-s)) ∧ X.s = deviationAt (s*(s-r))

theorem pair_increment {X : Example E} (hx : validPair X) (u w v : E)
    {cost : ℝ → ℝ} (hc : ∀ d, clippedChange d ≤ cost d) :
    2*(X.loss u (w+v)-X.loss u w-⟪X.grad u w,v⟫_ℝ) ≤
      2*(0.501*0.171)*pairFieldsSq X u v + 0.101*pairChange cost X u w v := by
  obtain ⟨⟨hk,hk'⟩,r,s,ht,hs⟩ := hx
  have h₁ := row_increment (X.x+u) (X.p+2 • u) w v hk (r*(r-s)) hc
  have h₂ := row_increment (X.y-u) (-(X.p+2 • u)) w v hk (s*(s-r)) hc
  have hp : X.p+2 • u = X.x+u-(X.y-u) := by unfold Example.p; rw [two_smul]; abel
  have he : logit (X.x+u) (X.p+2 • u) v = ⟪X.x+u,v⟫_ℝ * (⟪X.x+u,v⟫_ℝ-⟪X.y-u,v⟫_ℝ) := by
    rw [logit,hp,inner_sub_left]
  have hf : logit (X.y-u) (-(X.p+2 • u)) v = ⟪X.y-u,v⟫_ℝ * (⟪X.y-u,v⟫_ℝ-⟪X.x+u,v⟫_ℝ) := by
    simp only [logit,hp,neg_sub,inner_sub_left]
  rw [he] at h₁
  rw [hf] at h₂
  have h := mul_le_mul_of_nonneg_left (target_curvature r s (logit (X.x+u) (X.p+2 • u) w)
    (logit (X.y-u) (-(X.p+2 • u)) w) ⟪X.x+u,v⟫_ℝ ⟪X.y-u,v⟫_ℝ) hk
  have hh := mul_le_mul_of_nonneg_right hk' (show 0 ≤ pairFieldsSq X u v by
    unfold pairFieldsSq; positivity)
  rw [Example.grad, inner_add_left]
  simp only [Example.loss, ht, hs, pairChange, pairFieldsSq] at hh ⊢
  linarith only [h₁,h₂,h,hh]

variable {ι : Type*} [Fintype ι]

def stackBound (X : ι → Example E) (u : E) : Prop :=
  ∀ v, ∑ i, pairFieldsSq (X i) u v ≤ 3.33*(Fintype.card ι:ℝ)*‖v‖^2

def designChange (cost : ℝ → ℝ) (X : ι → Example E) (u w v : E) :=
  (Fintype.card ι:ℝ)⁻¹ * ∑ i, pairChange cost (X i) u w v

theorem empirical_remainder [Nonempty ι] {X : ι → Example E} {u : E}
    (hx : ∀ i, validPair (X i)) (hs : stackBound X u) (ρ : ℝ) (w v : E)
    {cost : ℝ → ℝ} (hc : ∀ d, clippedChange d ≤ cost d) :
    2*(empirical X ρ u (w+v)-empirical X ρ u w-⟪empGrad X ρ u w,v⟫_ℝ) ≤
      (ρ+0.571)*‖v‖^2+0.101*designChange cost X u w v := by
  have hn : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pair_increment (hx i) u w v hc)
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib] at h
  have hb : 2*(0.501*0.171)*(∑ i, pairFieldsSq (X i) u v) ≤
      (Fintype.card ι:ℝ)*(0.571*‖v‖^2) := by
    linarith [hs v,mul_nonneg hn.le (sq_nonneg ‖v‖)]
  have hm := mul_le_mul_of_nonneg_left h (inv_pos.mpr hn).le
  have hk := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hn).le
  rw [inv_mul_cancel_left₀ hn.ne'] at hk
  unfold empirical empGrad designChange
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,sum_inner,norm_add_sq_real]
  linarith only [hm,hk]

theorem empirical_step [Nonempty ι] {X : ι → Example E} {u : E}
    (hx : ∀ i, validPair (X i)) (hs : stackBound X u) (ρ : ℝ) (w v : E)
    (hv : w+v = update X ρ u w)
    {cost : ℝ → ℝ} (hc : ∀ d, clippedChange d ≤ cost d) :
    2*(empirical X ρ u (w+v)-empirical X ρ u w) ≤
      -(1-ρ-0.571)*‖v‖^2+0.101*designChange cost X u w v := by
  have he : v = -(2:ℝ) • empGrad X ρ u w := by
    apply add_left_cancel (a := w)
    rw [hv,update,neg_smul,sub_eq_add_neg]
  have hi : 2*⟪empGrad X ρ u w,v⟫_ℝ = -‖v‖^2 := by
    have hh := real_inner_self_eq_norm_sq v
    nth_rw 1 [he] at hh
    rw [real_inner_smul_left] at hh
    linarith
  linarith only [empirical_remainder hx hs ρ w v hc,hi]

open Filter Topology

def stepEnergy (w : ℕ → E) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ‖w (i+1)-w i‖^2

def pathChange (cost : ℝ → ℝ) (X : ι → Example E) (u : E) (w : ℕ → E) (n : ℕ) :=
  ∑ i ∈ Finset.range n, designChange cost X u (w i) (w (i+1)-w i)

omit [InnerProductSpace ℝ E] in
theorem stepEnergy_mono (w : ℕ → E) : Monotone (stepEnergy w) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold stepEnergy
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem empirical_nonnegative (X : ι → Example E) (hx : ∀ i, validPair (X i))
    {ρ : ℝ} (hr : 0 ≤ ρ) (u w : E) : 0 ≤ empirical X ρ u w := by
  unfold empirical
  apply add_nonneg (by positivity)
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro i _
  have hk := (hx i).1.1
  unfold Example.loss rowLoss
  positivity

theorem energy_path_step [Nonempty ι] {X : ι → Example E} {u : E}
    (hx : ∀ i, validPair (X i)) (hs : stackBound X u) {ρ : ℝ} {w : ℕ → E}
    (hw : ∀ n, w (n+1) = update X ρ u (w n))
    {cost : ℝ → ℝ} (hc : ∀ d, clippedChange d ≤ cost d) (n : ℕ) :
    2*(empirical X ρ u (w (n+1))-empirical X ρ u (w n)) ≤
      -(1-ρ-0.571)*(stepEnergy w (n+1)-stepEnergy w n) +
        0.101*(pathChange cost X u w (n+1)-pathChange cost X u w n) := by
  have h := empirical_step hx hs ρ (w n) (w (n+1)-w n) (by rw [add_sub_cancel,hw n]) hc
  simpa only [add_sub_cancel,stepEnergy,pathChange,Finset.sum_range_succ,add_sub_cancel_left] using h

omit [InnerProductSpace ℝ E] in
theorem energy_vanish {w : ℕ → E}
    (h : Tendsto (fun i => stepEnergy w (i+1)-stepEnergy w i) atTop (𝓝 0)) :
    Tendsto (fun i => ‖w (i+1)-w i‖) atTop (𝓝 0) := by
  simpa only [stepEnergy,Finset.sum_range_succ,add_sub_cancel_left,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

theorem path_cofinal [Nonempty ι] {X : ι → Example E} {u : E}
    (hx : ∀ i, validPair (X i)) (hs : stackBound X u) {ρ : ℝ} (hr : 0 ≤ ρ) {w : ℕ → E}
    (hw : ∀ n, w (n+1) = update X ρ u (w n))
    {cost : ℝ → ℝ} (hc : ∀ d, clippedChange d ≤ cost d)
    {b C : ℝ} (hb : b < (1-ρ-0.571)/0.101)
    (sub : ∀ n, ∃ N ≥ n, pathChange cost X u w N ≤ b*stepEnergy w N+C) :
    Tendsto (fun i => ‖w (i+1)-w i‖) atTop (𝓝 0) := by
  apply energy_vanish
  exact direction_cofinal (f := fun n => empirical X ρ u (w n))
    (J := pathChange cost X u w) (by simp [stepEnergy]) (by simp [pathChange])
    (stepEnergy_mono w) (fun n => empirical_nonnegative X hx hr u (w n))
    (energy_path_step hx hs hw hc) hb sub

theorem path_divergent [Nonempty ι] {X : ι → Example E} {u : E}
    (hx : ∀ i, validPair (X i)) (hs : stackBound X u) {ρ : ℝ} (hr : 0 ≤ ρ) {w : ℕ → E}
    (hw : ∀ n, w (n+1) = update X ρ u (w n))
    {cost : ℝ → ℝ} (hc : ∀ d, clippedChange d ≤ cost d)
    (hn : ¬ Tendsto (fun i => ‖w (i+1)-w i‖) atTop (𝓝 0)) :
    Tendsto (stepEnergy w) atTop atTop ∧ ∀ b : ℝ, b < (1-ρ-0.571)/0.101 →
      ∀ᶠ n in atTop, b < pathChange cost X u w n/stepEnergy w n := by
  exact direction_divergent (f := fun n => empirical X ρ u (w n))
    (by simp [stepEnergy]) (by simp [pathChange]) (stepEnergy_mono w)
    (fun n => empirical_nonnegative X hx hr u (w n))
    (energy_path_step hx hs hw hc) (fun h => hn (energy_vanish h))

end
end GaussianComparison.Attention.Shortcut
