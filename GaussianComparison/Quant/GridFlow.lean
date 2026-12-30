import GaussianComparison.Quant.RationalFlow
import GaussianComparison.Quant.CutoffPass

namespace GaussianComparison.Quant.GridFlow
open GridClock GridPass FieldDiscs FieldCompact FeatureState DriftFields DiscFlow
open Set Filter Topology Real Moving FieldPass Metric
open scoped NNReal
noncomputable section
abbrev Times (U : ℝ) := Icc (0:ℝ) U
def frac (t : ℝ) := (exp (-t) : ℂ)
def finite (p : ℕ → ℕ) (n : ℕ) (t : ℝ) := (GridClock.scale (p n) t : ℂ)

variable {p : ℕ → ℕ} {U V M B T R : ℝ} {f : ℝ → ℝ} {Y g : ℕ → ℕ → Values}
    {F : ℕ → Times U → State} {P : Times U → State} {v : Times U → ℝ≥0}
    {x : ℕ → Times U → ℝ≥0}

structure Tracks (p : ℕ → ℕ) (U V M : ℝ) (f : ℝ → ℝ) (Y g : ℕ → ℕ → Values)
    (F : ℕ → Times U → State) (P : Times U → State) (x : ℕ → Times U → ℝ≥0) : Prop where
  grows : Tendsto p atTop atTop
  good : Good p Y g U
  paths : Paths F P V M
  var : ∀ n t, variance (F n t) (finite p n t) = (x n t : ℝ)
  obs : ∀ n t j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ),
    read (F n t) (j,z,y) = path p Y n t j z y
  pred : ∀ n t j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ),
    read (drift (F n t) (finite p n t) (CutoffMoments.A f (x n t))
      (CutoffMoments.slope f (x n t))) (j,z,y) = path p g n t j z y

theorem nz (t : ℝ) : frac t ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'

variable (h : Tracks p U V M f Y g F P x)
include h

theorem limit : ∃ v : Times U → ℝ≥0, (∀ t, variance (P t) (frac t) = (v t : ℝ)) ∧
    Moves x v :=
  CutoffPass.limit h.paths (GridLimit.scales h.grows) (fun t => nz t) h.var

theorem converge (t : Times U) : Converges (fun n => F n t) atTop (P t) V M :=
  ⟨fun n => h.paths.approx n t,h.paths.limit t,h.paths.pos,h.paths.hm,
    fun j z hz hz' y hy hy' => along (h.paths.real j z hz hz' y hy hy') tendsto_id
      (tendsto_const_nhds (x:=t))⟩

theorem observe (t : Times U) (j : Tag) {z y : ℝ} (hz : 0 < z) (hz' : z < V)
    (hy : 0 < y) (hy' : y < V) :
    Tendsto (fun n => (Y n (index (p n) t) j z y : ℂ)) atTop (𝓝 (read (P t) (j,z,y))) :=
  ((converge h t).real j z hz hz' y hy hy').congr'
    (Eventually.of_forall fun n => h.obs n t j z hz.le y hy.le)

theorem predict (t : Times U) (j : Tag) {z y : ℝ} (hz : 0 < z) (hz' : z < V)
    (hy : 0 < y) (hy' : y < V) (hf : Measurable f) (hb : ∀ u, |f u| ≤ B)
    (hm : Moves x v) (hp : 0 < v t) (hr : (P t).R z ≠ 0) (hr' : (P t).R y ≠ 0) :
    Tendsto (fun n => (g n (index (p n) t) j z y : ℂ)) atTop
      (𝓝 (read (drift (P t) (frac t) (CutoffMoments.A f (v t))
        (CutoffMoments.slope f (v t))) (j,z,y))) := by
  obtain ⟨ha,hd⟩ := moments hf hb (along hm tendsto_id (tendsto_const_nhds (x:=t))) hp
  have hs : Tendsto (fun n => finite p n t) atTop (𝓝 (frac t)) :=
    along (GridLimit.scales h.grows) tendsto_id (tendsto_const_nhds (x:=t))
  exact (pass (converge h t) hs (nz t) ha hd (DiscIntegral.realBall hz hz')
    (DiscIntegral.realBall hy hy') hr hr' j).congr'
      (Eventually.of_forall fun n => h.pred n t j z hz.le y hy.le)

theorem rational (hU : 0 ≤ U) (hT : T ≤ U) (hR : R ≤ V)
    (hf : Measurable f) (hb : ∀ u, |f u| ≤ B) (hm : Moves x v)
    (hp : ∀ t ∈ Icc 0 T, 0 < v (projIcc 0 U hU t))
    (hr : ∀ t ∈ Icc 0 T, ∀ z ∈ DiscEstimate.disc R,
      (P (projIcc 0 U hU t)).R z ≠ 0) :
    RationalFlow.Rational (P ∘ projIcc 0 U hU)
      (rhs f frac (v ∘ projIcc 0 U hU) (P ∘ projIcc 0 U hU)) T R := by
  intro j z hz hz' y hy hy' t ht
  have ht' : t ∈ Icc 0 U := ⟨ht.1,ht.2.trans hT⟩
  have hg := h.good j (z,y)
  simp only [atPair,test,abs_of_pos hz,abs_of_pos hy] at hg
  let r := projIcc 0 U hU
  have he (u) (hu : u ∈ Icc 0 U) : (r u).val = u := by simp [r,projIcc_of_mem hU hu]
  have ho := observe h (r 0) j hz (hz'.trans_le hR) hy (hy'.trans_le hR)
  have ht1 := observe h (r t) j hz (hz'.trans_le hR) hy (hy'.trans_le hR)
  simp only [he 0 ⟨le_rfl,hU⟩,GridClock.zero] at ho
  rw [show (fun n => (Y n (index (p n) (r t)) j z y : ℂ)) =
      (fun n => (Y n (index (p n) t) j z y : ℂ)) by simp only [he t ht']] at ht1
  refine GridPass.integral h.grows ht' hg.1 hg.2 ho ht1 ?_
  intro u hu
  have hu' : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
  have hh := predict h (r u) j hz (hz'.trans_le hR) hy (hy'.trans_le hR) hf hb hm (hp _ hu')
    (hr _ hu' _ (ball_subset_closedBall (DiscIntegral.realBall hz hz')))
    (hr _ hu' _ (ball_subset_closedBall (DiscIntegral.realBall hy hy')))
  simp only [he u ⟨hu.1,hu'.2.trans hT⟩] at hh
  exact hh

end
end GaussianComparison.Quant.GridFlow
