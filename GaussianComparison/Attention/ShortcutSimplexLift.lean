import GaussianComparison.Attention.ShortcutSimplexDuration

/-! Paper VII. Transfer of the continued roots and the switch law to actual samples. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section

structure StrongSink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (z : E) : Prop where
  fixed : F z = z
  stable : attracts F z
  bound : ‖fderiv ℝ F z‖ < 1

structure BranchReady (ρ δ : ℝ) (z : Plane) : Prop where
  stable : StablePair ρ δ 1 z
  fixed : signedPlane ρ δ 1 z = z

variable {ρ M S δ ε D p γ l t : ℝ} {f s : ℝ → Plane} {z : Plane}

theorem SignedBranches.ready (h : SignedBranches ρ M S f s) :
    ∀ᶠ δ in 𝓝 (0:ℝ), BranchReady ρ δ (f δ) ∧ BranchReady ρ δ (s δ) ∧
      0.5 < (f δ).1 ∧ |(f δ).2| < 0.01 ∧ 0.5 < (s δ).2 ∧ |(s δ).1| < 0.01 ∧
      StablePair ρ δ 0 (0,S/simplexA) ∧
      reaches (signedPlane ρ δ 1) (0,S/simplexA) (s δ) := by
  have ha := semantic_axis h.slow (by norm_num : (0:ℝ)^2 ≤ 1)
  have ht := h.slow.near_stable ha.gate ha.plus ha.minus
  have hf := h.pos.limit
  have hs := h.sem.limit
  have hm : 0.5 < S/simplexA := by
    rw [lt_div_iff₀ (by norm_num [simplexA] : 0 < simplexA)]
    unfold simplexA
    linarith [h.slow.lower]
  have hz : |(0:ℝ)| < 0.01 := by norm_num
  filter_upwards [(positional_axis h.fast).stable h.pos,
    (semantic_axis h.slow (by norm_num : (1:ℝ)^2 ≤ 1)).stable h.sem,
    (continuous_fst.continuousAt.tendsto.comp hf).eventually (lt_mem_nhds h.fast.lower),(continuous_snd.continuousAt.tendsto.comp hf).abs.eventually (gt_mem_nhds hz),
    (continuous_snd.continuousAt.tendsto.comp hs).eventually (lt_mem_nhds hm),(continuous_fst.continuousAt.tendsto.comp hs).abs.eventually (gt_mem_nhds hz),
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ht,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.sem.basin] with
    δ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨⟨h₁.1,h₁.2⟩,⟨h₂.1,h₂.2⟩,h₃,h₄,h₅,h₆,h₇,h₈⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {m pad : ℕ} {Q : Fin m → E} {B J d : ℝ}

structure SignedDesign (u v : E) (Q : Fin m → E) (pad : ℕ) (B J d δ : ℝ) : Prop where
  frame : SimplexFrame u v Q
  axes : Axes u v
  weights : GramWeights m pad B J d δ
  dim : (m:ℝ) = d-1
  large : 18 ≤ d
  card : (Fintype.card (PairSlots m pad):ℝ) ≤ 4*d

theorem Axes.embedded (h : Axes u v) (z : Plane) :
    ⟪u,embedPair u v z⟫_ℝ = z.1 ∧ ⟪v,embedPair u v z⟫_ℝ = z.2 := by
  have he : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]
  simp [embedPair,inner_add_right,inner_smul_right,h.unitU,h.unitV,h.orth,he]

theorem SignedDesign.sink (h : SignedDesign u v Q pad B J d δ) (hl : 0 < l)
    (hz : BranchReady (1-2*l) δ z) :
    StrongSink (update (simplexDesign pad v Q B J d) l u) (embedPair u v z) := by
  obtain ⟨ha,hb,hc⟩ := hz.stable.attracts_update hl hz.fixed h.frame h.axes h.weights
    h.dim h.large h.card
  rw [one_smul] at ha hb hc
  exact ⟨ha,hb,hc⟩

theorem SignedDesign.off_sink (h : SignedDesign u v Q pad B J d δ) (hl : 0 < l)
    (hs : ActiveRoot (1-2*l) (simplexA^2) S)
    (hz : StablePair (1-2*l) δ 0 (0,S/simplexA)) :
    StrongSink (update (simplexDesign pad v Q B J d) l 0) (embedPair u v (0,S/simplexA)) := by
  have he := (semantic_axis hs (by norm_num : (0:ℝ)^2 ≤ 1)).fixed
  rw [signed_off] at he
  obtain ⟨ha,hb,hc⟩ := hz.attracts_update hl (by rw [signed_off]; exact he)
    h.frame h.axes h.weights h.dim h.large h.card
  rw [zero_smul] at ha hb hc
  exact ⟨ha,hb,hc⟩

def EmpiricalBand (F G : E → E) (w x y : E) (t D : ℝ) :=
  ∀ k : ℕ, ((k:ℝ) ≤ t-D → reaches F (G^[k] w) x) ∧
    (t+D ≤ (k:ℝ) → reaches F (G^[k] w) y)

theorem SignedDesign.band (h : SignedDesign u v Q pad B J d δ) {x y : Plane}
    (hb : SwitchBand (1-2*l) δ ε t D x y) :
    let X := simplexDesign pad v Q B J d
    EmpiricalBand (update X l u) (update X l 0) (ε • (u+v))
      (embedPair u v x) (embedPair u v y) t D := by
  intro X k
  have hg := h.frame.iter_plane h.axes h.weights l 0 (ε,ε) k
  rw [zero_smul,show embedPair u v (ε,ε) = ε • (u+v) by simp [embedPair,smul_add]] at hg
  unfold X
  rw [hg]
  have lift (a : Plane) (ha : reaches (signedPlane (1-2*l) δ 1) (restoreAt (1-2*l) δ ε k) a) :=
    h.frame.lift_reaches h.axes h.weights ha
  simp only [one_smul] at lift
  exact ⟨fun hk => lift x ((hb k).1 hk),fun hk => lift y ((hb k).2 hk)⟩


theorem signed_design_exists [FiniteDimensional ℝ E] (ha : Axes u v)
    (hm : Module.finrank ℝ E = m+1) (hd : 18 ≤ m+1) (pad : ℕ)
    (hn : (Fintype.card (PairSlots m pad):ℝ) ≤ 4*((m:ℝ)+1)) (hδ : |δ| ≤ 1/2) :
    ∃ (Q : Fin m → E) (B J : ℝ), 0 ≤ B ∧ 0 ≤ J ∧ SignedDesign u v Q pad B J ((m:ℝ)+1) δ := by
  have ht : 18 ≤ (m:ℝ)+1 := by exact_mod_cast hd
  obtain ⟨q,hq⟩ := simplex_frame ha hm (by omega)
  obtain ⟨b,j,hb,hj,hw⟩ := gram_weights_exist pad (by omega : 0 < m) ht hδ
  exact ⟨q,b,j,hb,hj,hq,ha,hw,by ring,ht,hn⟩

theorem SignedDesign.off_convergence (h : SignedDesign u v Q pad B J d δ)
    (hs : ActiveRoot (1-2*l) (simplexA^2) S) (he : 0 < ε) (ht : simplexA*ε ≤ S)
    (hl : 0 < l) :
    reaches (update (simplexDesign pad v Q B J d) l 0) (ε • (u+v))
      (embedPair u v (0,S/simplexA)) := by
  have ha : 0 < simplexA := by norm_num [simplexA]
  have hh : reaches (signedPlane (1-2*l) δ 0) (ε,ε) (0,S/simplexA) := by
    have hm := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by linarith [hs.decay] : 0 ≤ 1-2*l) (by linarith)).mul_const ε
    rw [zero_mul] at hm
    have hc := (hs.converges ⟨mul_pos ha he,ht⟩).div_const simplexA
    simp only [reaches,off_coordinates]
    exact hm.prodMk_nhds hc
  have hx := h.frame.lift_reaches h.axes h.weights hh
  rw [zero_smul,show embedPair u v (ε,ε) = ε • (u+v) by simp [embedPair,smul_add]] at hx
  exact hx

structure StrongBand (F G : E → E) (w x y a : E) (t D : ℝ) : Prop where
  fast : StrongSink F x
  slow : StrongSink F y
  off : StrongSink G a
  off_limit : reaches G w a
  restored : reaches F a y
  selection : EmpiricalBand F G w x y t D

theorem SignedBranches.strong_band (h : SignedBranches (1-2*l) M S f s)
    (hp : 0 < p) (hg : 0 < γ) :
    ∃ D > 0, ∀ᶠ n : ℕ in atTop,
      let δ := (n:ℝ)^(-γ)
      let ε := (n:ℝ)^(-p)
      let ρ := 1-2*l
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      {u v : V} {m pad : ℕ} {Q : Fin m → V} {B J d : ℝ},
      SignedDesign u v Q pad B J d δ →
      let X := simplexDesign pad v Q B J d
      let x := embedPair u v (f δ)
      let y := embedPair u v (s δ)
      StrongBand (update X l u) (update X l 0) (ε • (u+v)) x y
        (embedPair u v (0,S/simplexA))
        (mainScale (fastRate ρ) (slowRate ρ) (log ρ) p γ*log n) D ∧
      0.5 < ⟪u,x⟫_ℝ ∧ |⟪v,x⟫_ℝ| < 0.01 ∧ 0.5 < ⟪v,y⟫_ℝ ∧ |⟪u,y⟫_ℝ| < 0.01 := by
  obtain ⟨D,hd,ht⟩ := h.duration_dimension hp hg
  have hl : 0 < l := by linarith [h.rates.high]
  have hv := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨D,hd,?_⟩
  filter_upwards [ht,((shrinkBy_zero hg).comp hv).eventually h.ready,
    ((shrinkBy_zero hp).comp hv).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.01)),
    eventually_gt_atTop (0:ℕ)] with n hn hr he ho
  have hh : 0 < (n:ℝ) := by exact_mod_cast ho
  simp only [Function.comp_apply,shrinkBy_power _ hh] at hr he
  obtain ⟨hf,hs,hu,hv',hy,hx,ha,hb⟩ := hr
  dsimp only
  intro V _ _ u v m pad Q B J d hw
  have hr' := hw.frame.lift_reaches hw.axes hw.weights hb
  rw [one_smul] at hr'
  refine ⟨⟨hw.sink hl hf,hw.sink hl hs,hw.off_sink hl h.slow ha,
    hw.off_convergence h.slow (by positivity) ?_ hl,hr',hw.band hn⟩,?_⟩
  · unfold simplexA
    change (n:ℝ)^(-p) < 0.01 at he
    linarith [h.slow.lower]
  · simp only [(hw.axes.embedded _).1,(hw.axes.embedded _).2]
    exact ⟨hu,hv',hy,hx⟩

end
end GaussianComparison.Attention.Shortcut
