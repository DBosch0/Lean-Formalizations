import GaussianComparison.Attention.ShortcutFour
import GaussianComparison.Attention.ShortcutThird

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {ρ M S x y p l : ℝ} {f s : ℝ → Plane}

structure CancelPlane (ρ δ ε : ℝ) (a b c : Plane) (i j k : ℕ) : Prop where
  fast : BranchReady ρ δ a
  slow : BranchReady ρ δ b
  reflected : BranchReady ρ δ c
  ranks : 0.5 < a.1 ∧ |a.2| < 0.01 ∧ 0.5 < b.2 ∧ |b.1| < 0.01 ∧
    c.1 < -0.5 ∧ |c.2| < 0.01
  limits : FourLimits (signedPlane ρ δ 1) (signedPlane ρ δ 0) (ε,ε) a b c i j k

theorem SignedBranches.cancel_plane (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hx : 0 < x) (hy : x < y)
    (hu : y < secondScale (fastRate ρ) (slowRate ρ) p (mixPower ρ x)) :
    ∀ᶠ n : ℕ in atTop,
      let L := log n
      let δ := cancelMix ρ p x L
      let b := (n:ℝ)^(-mixPower ρ x)
      δ < 0 ∧ 0.5*b ≤ |δ| ∧ |δ| ≤ ratioFactor ρ*b ∧
      (y-x)/2*L ≤ (⌊y*L⌋₊:ℝ)-⌊x*L⌋₊ ∧
      CancelPlane ρ δ ((n:ℝ)^(-p)) (f δ) (s δ) (flipPos (f (-δ)))
        ⌊x*L⌋₊ ⌊y*L⌋₊ ⌈(p/slowRate ρ+1)*L⌉₊ := by
  have hg := h.rates.mix_pos hx
  have hi := sub_pos.mpr h.rates.triple.gap
  have hy' : y < p/slowRate ρ := hu.trans (sub_lt_self _ (div_pos hg hi))
  have hm := h.second_switch hp hx (hy.trans hy')
  have hb : ∀ᶠ L in atTop, |cancelMix ρ p x L| ≤ ratioFactor ρ*shrinkBy (mixPower ρ x) L :=
    hm.mono fun _ he => he.2.2.1
  have hd := (shrink_controls hp hg hb).1
  have hn := hd.neg
  rw [neg_zero] at hn
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ),hl.eventually hm,hl.eventually (h.first_switch hp hg hb),
    hl.eventually (h.third_switch hp hx hy hu),hl.eventually (h.ceil_switch hp hd),
    hl.eventually (floor_separation hx hy),hl.eventually (hd.eventually h.ready),
    hl.eventually (hn.eventually h.ready)] with n hpos ha h₁ h₃ h₄ he hf hr
  have hz : 0 < (n:ℝ) := by exact_mod_cast hpos
  dsimp only
  rw [← shrinkBy_power _ hz,← shrinkBy_power _ hz]
  obtain ⟨hneg,hlo,hhi,h₂⟩ := ha
  obtain ⟨hu',hv,hp',hq,hw,ht,_⟩ := hf
  obtain ⟨ha',_,hj,hk,_⟩ := hr
  have hc := ha'.flip
  simp only [neg_neg] at hc
  exact ⟨hneg,hlo,hhi,he,hu',hv,hc,⟨hp',hq,hw,ht,neg_lt_neg hj,hk⟩,h₁,h₂,h₃,h₄⟩


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E}

theorem abs_rank_near {a b : E} (h : Axes u v)
    (hu : 0.5 < |⟪u,a⟫_ℝ|) (hv : |⟪v,a⟫_ℝ| < 0.01)
    (hb : dist b a < 0.1) : |⟪v,b⟫_ℝ| < |⟪u,b⟫_ℝ| := by
  have hd (w : E) (hw : ‖w‖ = 1) :
      |⟪w,b⟫_ℝ-⟪w,a⟫_ℝ| < 0.1 := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans_lt (by rwa [hw,one_mul,← dist_eq_norm])
  have hl := (abs_sub_abs_le_abs_sub ⟪v,b⟫_ℝ ⟪v,a⟫_ℝ).trans_lt (hd v h.unitV)
  have hh := (abs_sub_abs_le_abs_sub ⟪u,a⟫_ℝ ⟪u,b⟫_ℝ).trans_lt
    (by rw [abs_sub_comm]; exact hd u h.unitU : |⟪u,a⟫_ℝ-⟪u,b⟫_ℝ| < 0.1)
  linarith

theorem CancelPlane.samples [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {δ ε : ℝ} {a b c : Plane} {i j k m pad : ℕ} {Q : Fin m → E} {B J d : ℝ}
    (h : CancelPlane (1-2*l) δ ε a b c i j k) (hl : 0 < l)
    (hd : SignedDesign u v Q pad B J d δ) {r : ℝ} (hr : 0 < r) :
    ∃ U ∈ 𝓝 (tokenDesign pad v Q B J), IsOpen U ∧
      0 < Measure.pi (fun _ : PairSlots m pad => tokenLaw E) U ∧ ∀ Y ∈ U,
      let F := rawUpdate v d l u Y
      let G := rawUpdate v d l 0 Y
      ∃ X Y Z, dist X (embedPair u v a) < r ∧ dist Y (embedPair u v b) < r ∧
        dist Z (embedPair u v c) < r ∧
        StrongSink F X ∧ StrongSink F Y ∧ StrongSink F Z ∧
        |⟪v,X⟫_ℝ| < |⟪u,X⟫_ℝ| ∧ |⟪u,Y⟫_ℝ| < |⟪v,Y⟫_ℝ| ∧ |⟪v,Z⟫_ℝ| < |⟪u,Z⟫_ℝ| ∧
        FourLimits F G (ε • (u+v)) X Y Z i j k := by
  obtain ⟨U,hu,ho,hp,ht⟩ := (hd.four h.limits).raw (hd.sink hl h.fast)
    (hd.sink hl h.slow) (hd.sink hl h.reflected) (lt_min hr (by norm_num : (0:ℝ) < 0.1))
  refine ⟨U,hu,ho,hp,?_⟩
  intro W hw
  obtain ⟨X,Y,Z,hx,hy,hz,h₁,h₂,h₃,h₄⟩ := ht W hw
  obtain ⟨ha,hb,hc,hd',he,hf⟩ := h.ranks
  have hv : Axes v u := ⟨hd.axes.unitV,hd.axes.unitU,by rw [real_inner_comm,hd.axes.orth]⟩
  refine ⟨X,Y,Z,(lt_min_iff.mp hx).1,(lt_min_iff.mp hy).1,(lt_min_iff.mp hz).1,h₁,h₂,h₃,
    ranking_near hd.axes ?_ ?_ (lt_min_iff.mp hx).2,
    ranking_near hv ?_ ?_ (lt_min_iff.mp hy).2,
    abs_rank_near hd.axes ?_ ?_ (lt_min_iff.mp hz).2,h₄⟩
  · rwa [(hd.axes.embedded _).1]
  · rwa [(hd.axes.embedded _).2]
  · rwa [(hd.axes.embedded _).2]
  · rwa [(hd.axes.embedded _).1]
  · rw [(hd.axes.embedded _).1]; linarith [neg_le_abs c.1]
  · rwa [(hd.axes.embedded _).2]

end
end GaussianComparison.Attention.Shortcut
