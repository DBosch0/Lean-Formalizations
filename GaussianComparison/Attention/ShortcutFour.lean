import GaussianComparison.Attention.ShortcutTwo

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Metric Set MeasureTheory
noncomputable section

structure FourLimits {E : Type*} [TopologicalSpace E] (F G : E → E)
    (w x y z : E) (i j k : ℕ) : Prop where
  first : reaches F w x
  second : reaches F (G^[i] w) y
  third : reaches F (G^[j] w) z
  last : reaches F (G^[k] w) y

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : P} {F G : P → E → E} {w x y z : E} {i j k : ℕ}

theorem FourLimits.nearby [CompleteSpace E] (h : FourLimits (F a) (G a) w x y z i j k)
    (hf : ContDiff ℝ 1 (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hx : StrongSink (F a) x) (hy : StrongSink (F a) y) (hz : StrongSink (F a) z)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝 a, ∃ X Y Z, dist X x < r ∧ dist Y y < r ∧ dist Z z < r ∧
      StrongSink (F t) X ∧ StrongSink (F t) Y ∧ StrongSink (F t) Z ∧
      FourLimits (F t) (G t) w X Y Z i j k := by
  obtain ⟨_,X,hX,hx'⟩ := hx.branch hf
  obtain ⟨_,Y,hY,hy'⟩ := hy.branch hf
  obtain ⟨_,Z,hZ,hz'⟩ := hz.branch hf
  have ht : Tendsto (fun t => (t,w)) (𝓝 a) (𝓝 (a,w)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hX.limit.eventually (ball_mem_nhds _ hr),hY.limit.eventually (ball_mem_nhds _ hr),
    hZ.limit.eventually (ball_mem_nhds _ hr),hx',hy',hz',
    ht.eventually (hX.basin_near hf.continuous h.first),
    ht.eventually (hY.after_iterate hf.continuous hg h.second),
    ht.eventually (hZ.after_iterate hf.continuous hg h.third),
    ht.eventually (hY.after_iterate hf.continuous hg h.last)] with
    t ha hb hc hd he hf' h₁ h₂ h₃ h₄
  exact ⟨_,_,_,ha,hb,hc,hd,he,hf',h₁,h₂,h₃,h₄⟩

omit [InnerProductSpace ℝ E] in
theorem FourLimits.band_lower {F G : E → E} (h : FourLimits F G w x y z i j k)
    (R : E → Prop) (hy : ¬ R y) (hz : R z) {D T : ℝ}
    (early : ∀ n : ℕ, (n:ℝ) ≤ T-D → ∃ q, reaches F (G^[n] w) q ∧ R q)
    (late : ∀ n : ℕ, T+D ≤ (n:ℝ) → ∃ q, reaches F (G^[n] w) q ∧ ¬ R q) :
    (j:ℝ)-i < 2*D := by
  have ha : T-D < (i:ℝ) := by
    by_contra! he
    obtain ⟨q,hq,hr⟩ := early i he
    exact hy ((tendsto_nhds_unique hq h.second) ▸ hr)
  have hb : (j:ℝ) < T+D := by
    by_contra! he
    obtain ⟨q,hq,hr⟩ := late j he
    exact hr ((tendsto_nhds_unique h.third hq) ▸ hz)
  linarith

theorem floor_separation {x y : ℝ} (hp : 0 < x) (h : x < y) :
    ∀ᶠ L : ℝ in atTop, (y-x)/2*L ≤ (⌊y*L⌋₊:ℝ)-⌊x*L⌋₊ := by
  have ht : Tendsto (fun L : ℝ => (y-x)/2*L) atTop atTop :=
    tendsto_id.const_mul_atTop (half_pos (sub_pos.mpr h))
  filter_upwards [ht.eventually (eventually_ge_atTop 1),eventually_ge_atTop (0:ℝ)] with L hl hL
  linarith [Nat.floor_le (mul_nonneg hp.le hL),Nat.lt_floor_add_one (y*L)]


theorem FourLimits.raw [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u v : E} {m pad : ℕ} {Q : Fin m → E} {B J d l : ℝ}
    (h : FourLimits (update (simplexDesign pad v Q B J d) l u)
      (update (simplexDesign pad v Q B J d) l 0) w x y z i j k)
    (hx : StrongSink (update (simplexDesign pad v Q B J d) l u) x)
    (hy : StrongSink (update (simplexDesign pad v Q B J d) l u) y)
    (hz : StrongSink (update (simplexDesign pad v Q B J d) l u) z)
    {r : ℝ} (hr : 0 < r) :
    ∃ U ∈ 𝓝 (tokenDesign pad v Q B J), IsOpen U ∧
      0 < Measure.pi (fun _ : PairSlots m pad => tokenLaw E) U ∧ ∀ Y ∈ U,
      let F := rawUpdate v d l u Y
      let G := rawUpdate v d l 0 Y
      ∃ X Y Z, dist X x < r ∧ dist Y y < r ∧ dist Z z < r ∧
        StrongSink F X ∧ StrongSink F Y ∧ StrongSink F Z ∧
        FourLimits F G w X Y Z i j k := by
  rw [← raw_design,← raw_design] at h
  rw [← raw_design] at hx hy hz
  exact raw_open_positive (h.nearby (raw_smooth _ _ _ _) (raw_smooth _ _ _ _).continuous hx hy hz hr)

theorem SignedDesign.four {u v : E} {m pad : ℕ} {Q : Fin m → E} {B J d l δ ε : ℝ}
    {a b c : Plane} (h : SignedDesign u v Q pad B J d δ)
    (ht : FourLimits (signedPlane (1-2*l) δ 1) (signedPlane (1-2*l) δ 0) (ε,ε) a b c i j k) :
    let X := simplexDesign pad v Q B J d
    FourLimits (update X l u) (update X l 0) (ε • (u+v))
      (embedPair u v a) (embedPair u v b) (embedPair u v c) i j k := by
  have he : embedPair u v (ε,ε) = ε • (u+v) := by simp [embedPair,smul_add]
  dsimp only
  rw [← he]
  exact ⟨h.off_on (K := 0) ht.first,h.off_on ht.second,h.off_on ht.third,h.off_on ht.last⟩

end
end GaussianComparison.Attention.Shortcut
