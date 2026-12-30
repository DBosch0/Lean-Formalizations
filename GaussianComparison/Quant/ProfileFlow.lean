import GaussianComparison.Quant.FitFlow
import GaussianComparison.Quant.PooledRisk

/-! The midpoint identity follows from solutions at the three profiles. -/
namespace GaussianComparison.Quant.ProfileFlow
open ProfileSpace ProfileGroup SpectralProfile ShiftUnique FitFlow DriftFields FieldDiscs DiscEstimate
open MeasureTheory Set Metric Topology Filter
open scoped NNReal
noncomputable section

variable {a h v : ℝ} {x y z : space a h v}

structure Initial (x : space a h v) (X : State) (μ : Law a h) : Prop where
  spec : ∀ j, moment j μ = x.val (.inl j)
  R : ∀ t : ℝ, 0 ≤ t → X.R t =
    ((∫ l, ((l:ℝ)+t)⁻¹ ∂(μ : Measure (Icc a h))) : ℝ)
  J : ∀ q : ℚ, X.J ↑|(q:ℝ)| = x.val (.inr (.inl q))
  L : ∀ q : ℚ, X.L ↑|(q:ℝ)| = x.val (.inr (.inr (.inl q)))
  K : ∀ q r : ℚ, X.K ↑|(q:ℝ)| ↑|(r:ℝ)| = x.val (.inr (.inr (.inr (q,r))))
  B : X.B = 0
  cont : ∀ j, ∀ t : ℝ, Continuous (fun w : ℝ => read X (j,↑|w|,↑|t|)) ∧
    Continuous (fun w : ℝ => read X (j,↑|t|,↑|w|))

variable {X Y Z : State} {μ ν ρ : Law a h}

theorem law (hx : Initial x X μ) (hy : Initial y Y ν)
    (he : ∀ j, x.val (.inl j) = y.val (.inl j)) : μ = ν := by
  refine tendsto_nhds_unique (f:=fun _ : ℕ => μ) (l:=atTop) tendsto_const_nhds
    (SpectralProfile.weak ?_)
  intro i
  rw [hy.spec,← he,← hx.spec]
  exact tendsto_const_nhds

theorem equal {g k : ℂ → ℂ → ℂ}
    (hc : ∀ t : ℝ, Continuous (fun w : ℝ => g ↑|w| ↑|t|) ∧ Continuous (fun w : ℝ => g ↑|t| ↑|w|))
    (hd : ∀ t : ℝ, Continuous (fun w : ℝ => k ↑|w| ↑|t|) ∧ Continuous (fun w : ℝ => k ↑|t| ↑|w|))
    (he : ∀ q r : ℚ, g ↑|(q:ℝ)| ↑|(r:ℝ)| = k ↑|(q:ℝ)| ↑|(r:ℝ)|)
    (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) : g u w = k u w := by
  have hh (q : ℚ) : g ↑|(q:ℝ)| ↑|w| = k ↑|(q:ℝ)| ↑|w| :=
    congrFun (Rat.denseRange_cast.equalizer (hc q).2 (hd q).2 (funext (he q))) w
  simpa [abs_of_nonneg hu,abs_of_nonneg hw] using
    congrFun (Rat.denseRange_cast.equalizer (hc w).1 (hd w).1 (funext hh)) u

theorem common (hx : Initial x X μ) (hy : Initial y Y ν)
    (he : ∀ j, x.val (.inl j) = y.val (.inl j))
    (hl : ∀ q, x.val (.inr (.inr (.inl q))) = y.val (.inr (.inr (.inl q))))
    (j : Tag) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    read (fit X) (j,u,w) = read (fit Y) (j,u,w) := by
  cases j
  · change X.R u = Y.R u
    rw [hx.R u hu,hy.R u hu,law hx hy he]
  · rfl
  · refine equal (g:=fun b _ => X.L b) (k:=fun b _ => Y.L b)
      (hx.cont .L) (hy.cont .L) ?_ u w hu hw
    intro q r
    rw [hx.L,hy.L,hl]
  · exact hx.B.trans hy.B.symm
  rfl

theorem start (hx : Initial x X μ) (hy : Initial y Y ν) (hz : Initial z Z ρ)
    (he : ∀ j, x.val (.inl j) = y.val (.inl j))
    (hl : ∀ q, x.val (.inr (.inr (.inl q))) = y.val (.inr (.inr (.inl q))))
    (hm : ∀ i, z.val i = (x.val i+y.val i)/2)
    (j : Tag) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    read (avg X Y) (j,u,w) = read Z (j,u,w) := by
  have h1 (i) : x.val (.inl i) = z.val (.inl i) := by rw [hm,← he]; ring
  have h2 (q) : x.val (.inr (.inr (.inl q))) = z.val (.inr (.inr (.inl q))) := by
    rw [hm,← hl]; ring
  have h3 := common hx hz h1 h2 j u w hu hw
  have h4 : (read X (j,u,w) + read Y (j,u,w))/2 = read Z (j,u,w) := by
    refine equal (g:=fun b c => (read X (j,b,c) + read Y (j,b,c))/2)
      (k:=fun b c => read Z (j,b,c)) (fun t => ⟨
        (((hx.cont j t).1).add (hy.cont j t).1).div_const 2,
        (((hx.cont j t).2).add (hy.cont j t).2).div_const 2⟩) (hz.cont j) ?_ u w hu hw
    intro q r
    cases j
    · simp only [FieldDiscs.read,hx.R _ (abs_nonneg _),hy.R _ (abs_nonneg _),
        hz.R _ (abs_nonneg _),← law hx hy he,← law hx hz h1]; ring
    · simp only [FieldDiscs.read,hx.J,hy.J,hz.J,hm]; push_cast; rfl
    · simp only [FieldDiscs.read,hx.L,hy.L,hz.L,hm]; push_cast; rfl
    · simp [FieldDiscs.read,hx.B,hy.B,hz.B]
    simp only [FieldDiscs.read,hx.K,hy.K,hz.K,hm]; push_cast; rfl
  cases j <;> first | exact h3 | exact h4

variable {f : ℝ → ℝ} {s : ℝ → ℂ} {B : ℝ}

/-- A local extension of the path can depend on the time horizon. -/
def Solves (f : ℝ → ℝ) (s : ℝ → ℂ) (x : space a h v) (g : ℝ → ℂ) :=
  ∀ T : ℝ, 0 ≤ T → ∃ (P : ℝ → State) (c : ℝ → ℝ≥0) (μ : Law a h) (V M : ℝ),
    0 < V ∧ 0 < M ∧ ShiftUnique.Path f s c P T V M ∧ Initial x (P 0) μ ∧
    (P T).K 0 0 = g T

theorem shrink {P : ℝ → State} {c : ℝ → ℝ≥0} {T V M r C : ℝ}
    (hp : ShiftUnique.Path f s c P T V M) (hr : r ≤ V) (hm : M ≤ C) :
    ShiftUnique.Path f s c P T r C := by
  have h := RealFlow.restrictRegular hp.toRegular hr
  exact ⟨⟨fun t ht i hi => (h.cap t ht i hi).trans hm,h.left,h.right⟩,
    (fun t ht z hz y hy => hp.joint t ht z (closedBall_subset_closedBall hr hz)
      y (closedBall_subset_closedBall hr hy)),
    (fun j z hz hz' y hy hy' => hp.cont j z hz (hz'.trans_le hr) y hy (hy'.trans_le hr)),
    (fun j z hz hz' y hy hy' => hp.eqn j z hz (hz'.trans_le hr) y hy (hy'.trans_le hr)),
    hp.nz,hp.var,hp.pos⟩

variable (hf : Measurable f) (hb : ∀ r, |f r| ≤ B)
    (hs : ContinuousOn s (Ici 0)) (hn : ∀ t ≥ 0, s t ≠ 0)
include hf hb hs hn

theorem path {g k d : ℝ → ℂ}
    (hx : Solves f s x g) (hy : Solves f s y k) (hz : Solves f s z d)
    (he : ∀ j, x.val (.inl j) = y.val (.inl j))
    (hl : ∀ q, x.val (.inr (.inr (.inl q))) = y.val (.inr (.inr (.inl q))))
    (hm : ∀ i, z.val i = (x.val i+y.val i)/2)
    (t : ℝ) (ht : 0 ≤ t) : (g t+k t)/2 = d t := by
  obtain ⟨P,c,μ,V,M,hV,hM,hp,h1,eg⟩ := hx t ht
  obtain ⟨Q,b,ν,U,N,hU,_,hq,h2,ek⟩ := hy t ht
  obtain ⟨Z,e,ρ,W,O,hW,_,hz',h3,ed⟩ := hz t ht
  have hc := hs.mono (show Icc 0 t ⊆ Ici (0:ℝ) from Icc_subset_Ici_self)
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C := max (max M N) (max O A)
  have h4 : max M N ≤ C := le_max_left ..
  have h5 : max O A ≤ C := le_max_right ..
  let r := min (min V U) W
  have h6 : r ≤ min V U := min_le_left ..
  have h7 : r ≤ W := min_le_right ..
  have h8 := (le_max_left ..).trans h4
  rw [← eg,← ek,← ed]
  exact prediction (shrink hp (h6.trans (min_le_left ..)) h8)
    (shrink hq (h6.trans (min_le_right ..)) ((le_max_right ..).trans h4))
    (shrink hz' h7 ((le_max_left ..).trans h5)) (lt_min (lt_min hV hU) hW)
    (hM.trans_le h8) hf hb hc (fun a ha => hn a ha.1)
    (fun a ha => (hA a ha).trans ((le_max_right ..).trans h5))
    (fun j u hu _ w hw _ => common h1 h2 he hl j u w hu.le hw.le)
    (fun j u hu _ w hw _ => start h1 h2 h3 he hl hm j u w hu.le hw.le) t ⟨ht,le_rfl⟩

theorem affinity {F : space a h v → ℝ}
    (sol : ∀ x, ∃ g, Solves f s x g ∧ Tendsto g atTop (𝓝 (F x : ℂ)))
    (x y z : space a h v)
    (hm : ∀ i, z.val i = (x.val i+y.val i)/2)
    (he : ∀ i, x.val (idx i) = y.val (idx i)) : (F x+F y)/2 = F z := by
  obtain ⟨g,hg,h1⟩ := sol x
  obtain ⟨k,hk,h2⟩ := sol y
  obtain ⟨d,hd,h3⟩ := sol z
  apply Complex.ofReal_injective
  push_cast
  refine tendsto_nhds_unique (((h1.add h2).div_const 2).congr' ?_) h3
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact path hf hb hs hn hg hk hd (fun i => he (.inl i))
    (fun q => he (.inr (.inr q))) hm t ht
end
end GaussianComparison.Quant.ProfileFlow
