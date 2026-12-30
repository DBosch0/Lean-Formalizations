import GaussianComparison.Quant.RotationLaw
import GaussianComparison.Quant.ProfileFlow

namespace GaussianComparison.Quant.FiniteTime
open Set Filter Topology MeasureTheory Rotation FieldDiscs FieldCompact GridClock
open GridFlow FeatureState HaarPath TypicalPath RotationLaw ShiftUnique
noncomputable section
variable {b : Params} {U ε : ℝ} {hu : 0 ≤ U}
    {Q R : TypicalPath.Limit b U hu} {S : Series b}

def Starts (S : Series b) (Q : TypicalPath.Limit b U hu) :=
  ∀ j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), Q.Y (projIcc 0 U hu 0) j z y = S.Y j z y

theorem unique (hQ : Starts S Q) (hR : Starts S R) (t : Times U) (j : Tag)
    {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    Q.Y t j z y = R.Y t j z y := by
  obtain ⟨x,ap,V,M,hV,hM,hp⟩ := Q.solution
  obtain ⟨v,aq,W,N,hW,hN,hq⟩ := R.solution
  have hC := hM.trans (le_max_left M N)
  have hp' := ProfileFlow.shrink hp (min_le_left V W) (le_max_left M N)
  have hq' := ProfileFlow.shrink hq (min_le_right V W) (le_max_right M N)
  have hi (l : Tag) (u : ℝ) (hu' : 0 < u) (_ : u < min V W)
      (w : ℝ) (hw : 0 < w) (_ : w < min V W) :
      read (Q.P (projIcc 0 U hu 0)) (l,u,w) = read (R.P (projIcc 0 U hu 0)) (l,u,w) := by
    rw [(Q.matchesFields _).1 _ _ hu'.le _ hw.le,(R.matchesFields _).1 _ _ hu'.le _ hw.le,
      hQ _ _ hu'.le _ hw.le,hR _ _ hu'.le _ hw.le]
  have hh := globalUnique hp' hq' ap aq (lt_min hV hW) (zero_lt_one.trans_le hC)
    b.mono.measurable b.bound (fun u _ => (ActiveInterval.fracDeriv u).continuousAt.continuousWithinAt)
    (fun u _ => nz u) (fun _ h => (ActiveInterval.fracBound h).2.trans hC) hi _ t.property j hz hy
  simp only [Function.comp_apply,projIcc_of_mem hu t.property,Subtype.coe_eta] at hh
  exact Complex.ofReal_injective (((Q.matchesFields t).1 j z hz y hy).symm.trans
    (hh.trans ((R.matchesFields t).1 j z hz y hy)))

theorem extract (S : Series b) (hu : 0 ≤ U)
    (event : ∀ n, Set (Mat (S.A n))) (he : 0 < ε)
    (hb : ∃ᶠ n in atTop, ε ≤ (S.law n).real (event n)) :
    ∃ (φ : ℕ → ℕ) (O : ∀ n, Mat (S.A (φ n)))
      (hO : ∀ n, O n ∈ Matrix.orthogonalGroup (Fin (S.A (φ n)).n) ℝ)
      (Q : TypicalPath.Limit b U hu), Starts S Q ∧ (∀ n, O n ∈ event (φ n)) ∧
        Converges (fun n => ⟨S.A (φ n),O n,hO n⟩) Q.Y := by
  obtain ⟨φ,O,hO,hφ,hev,ht,_⟩ := RotationLaw.choose S (0,0) hu event he hb
  obtain ⟨ψ,L,hψ,hl⟩ := TypicalPath.extract ht hu S.pos S.var
  refine ⟨φ ∘ ψ,fun n => O (ψ n),fun n => hO (ψ n),L,?_,fun n => hev _,hl⟩
  intro j z hz y hy
  let t := projIcc 0 U hu 0
  have ht0 : (t:ℝ) = 0 := by simp [t]
  have h1 := (hl j {(t,z,y)} isCompact_singleton).tendsto_at (mem_singleton _)
  refine tendsto_nhds_unique h1 (((S.start j z hz y hy).comp
    (hφ.comp hψ.tendsto_atTop)).congr' ?_)
  filter_upwards with n
  simp only [seqField,fields,atPair,layer,ht0,GridClock.zero,abs_of_nonneg hz,abs_of_nonneg hy,
    Function.comp_apply,Rotation.start _ _ hz hy]

def value (A : Input b) (O : Mat A) (j : Tag) (t z y : ℝ) :=
  PrefixError.observation A.m A.T A.n b.f j z y (index A.n t) (dirs A.e O)

def Uniform (S : Series b) (Q : TypicalPath.Limit b U hu) :=
  ∀ j, ∀ K : Set (Times U × Pair), IsCompact K → (∀ x ∈ K, 0 ≤ x.2.1 ∧ 0 ≤ x.2.2) → ∀ ε > (0:ℝ),
    Tendsto (fun n => (S.law n).real {O | ∃ x ∈ K, ε ≤
      dist (Q.Y x.1 j x.2.1 x.2.2) (value (S.A n) O j x.1 |x.2.1| |x.2.2|)}) atTop (𝓝 0)

theorem uniform (h : Starts S Q) : Uniform S Q := by
  intro j K hK hpos δ hd
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  by_contra! hb
  obtain ⟨φ,O,hO,R,hR,hev,hc⟩ := extract S hu _ he hb
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp (hc j K hK) δ hd).exists
  obtain ⟨x,hx,hbad⟩ := hev n
  have hl := hn x hx
  rw [unique h hR x.1 j (hpos x hx).1 (hpos x hx).2] at hbad
  exact hbad.not_gt hl

theorem existsPath (S : Series b) (hu : 0 ≤ U) :
    ∃ Q : TypicalPath.Limit b U hu, Starts S Q ∧ Uniform S Q := by
  have h (n) := (S.haar n).prob
  obtain ⟨_,_,_,Q,hQ,_⟩ := extract S hu (fun _ => univ) zero_lt_one
    (Eventually.frequently (Eventually.of_forall fun n => by simp))
  exact ⟨Q,hQ,uniform hQ⟩
end
end GaussianComparison.Quant.FiniteTime
