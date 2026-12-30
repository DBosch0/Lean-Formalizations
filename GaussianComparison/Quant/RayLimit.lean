import GaussianComparison.Quant.RayJet
import GaussianComparison.Quant.FiniteTime

namespace GaussianComparison.Quant.RayLimit
open Set Filter Topology Rotation FieldDiscs GridClock GridFlow TypicalPath RotationLaw
open FieldCompact FeatureState FiniteTime DriftFields
open scoped NNReal
noncomputable section
variable {b : Params} {U W w z y : ℝ} {hu : 0 ≤ U}
    {Q : TypicalPath.Limit b U hu} {S : Series b} {s : ℕ → Sample b}

theorem finite (r : Sample b) (t : ℝ) (hz : 0 ≤ z) :
    1/(b.H+z) ≤ obs r (layer r t) .R z 0 := by
  have hl := RotationField.lt r t
  obtain ⟨c,hc,_,_,he⟩ := CompressedMetric.traces _ _ (RotationField.onto r t)
    (HaarSpace.dim r.input.e hl.le) (H:=b.H)
    (fun x hx => by simpa [hx] using (budget r hl.le).upper x)
  rw [see r hl.le .R hz le_rfl]
  change _ ≤ TraceStep.total _ _ _ / _
  rw [TraceStep.total,LinearMap.id_comp,(he z hz).1]
  exact (SpreadBound.empirical (c:=fun i => c i+z)
    (add_pos_of_pos_of_nonneg (state r (layer r t)).pos hz)
    (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le b.large) hz)
    (Nat.sub_pos_of_lt hl) (fun i => ⟨add_le_add_left (hc i).1 _,add_le_add_left (hc i).2 _⟩)).1

def Pointwise (s : ℕ → Sample b) (Q : TypicalPath.Limit b U hu) :=
  ∀ t : Times U, ∀ j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ),
    Tendsto (fun n => fields s n t j z y) atTop (𝓝 (Q.Y t j z y))

theorem select (hQ : Starts S Q) (z y : ℝ) :
    ∃ r : ℕ → Sample b, Typical r U S.W S.w ∧ Pointwise r Q ∧
      ∀ j, GridLimit.Errors (width ∘ r) U j
        (fun n i => atPair (obs (r n) i) j (z,y))
        (fun n i => atPair (pred (r n) i) j (z,y)) := by
  have h (n) := (S.haar n).prob
  obtain ⟨φ,O,hO,hφ,_,ht,he⟩ := RotationLaw.choose S (z,y) hu (fun _ => univ) zero_lt_one
    (Eventually.frequently (Eventually.of_forall fun n => by simp))
  obtain ⟨ψ,R,hψ,hc⟩ := TypicalPath.extract ht hu S.pos S.var
  have hs := hψ.tendsto_atTop
  refine ⟨_,TypicalPath.subseq ht hs,?_,fun j ε hε => hs.eventually (he j ε hε)⟩
  intro t j x hx v hv
  have hl := (hc j {(t,x,v)} isCompact_singleton).tendsto_at (mem_singleton _)
  have hr : Starts S R := by
    intro l a ha d hd
    let u := projIcc 0 U hu 0
    have ht0 : (u:ℝ) = 0 := by simp [u]
    have h1 := (hc l {(u,a,d)} isCompact_singleton).tendsto_at (mem_singleton _)
    refine tendsto_nhds_unique h1 (((S.start l a ha d hd).comp
      (hφ.comp hs)).congr' ?_)
    filter_upwards with n
    simp only [FieldCompact.seqField,fields,FieldCompact.atPair,layer,ht0,GridClock.zero,
      abs_of_nonneg ha,abs_of_nonneg hd,Function.comp_apply,Rotation.start _ _ ha hd]
  rw [FiniteTime.unique hQ hr t j hx hv]
  simpa only [FieldCompact.seqField,FieldCompact.atPair,abs_of_nonneg hx,abs_of_nonneg hv] using hl

theorem positive (h : Pointwise s Q) (t : Times U) (hz : 0 ≤ z) :
    1/(b.H+z) ≤ (Q.P t |>.R z).re ∧ (Q.P t).R z ≠ 0 := by
  have he : (Q.P t).R z = Q.Y t .R z 0 := (Q.matchesFields t).1 .R z hz 0 le_rfl
  have hl := ge_of_tendsto (h t .R z hz 0 le_rfl) (Eventually.of_forall fun n => finite (s n) t hz)
  rw [he,Complex.ofReal_re]
  exact ⟨hl,Complex.ofReal_ne_zero.mpr ((one_div_pos.mpr
    (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le b.large) hz)).trans_le hl).ne'⟩

variable {v : ℝ → ℝ≥0}
def flow (Q : TypicalPath.Limit b U hu) (v : ℝ → ℝ≥0) :=
  DiscFlow.rhs b.f frac v (Q.P ∘ projIcc 0 U hu)

theorem pass {I : Type*} {l : Filter I} {F : I → State} {t : ℝ}
    {d : I → ℂ} {x : I → ℝ≥0} (h : Pointwise s Q)
    (hv : GridSolution.Solves b.f U (Q.P ∘ projIcc 0 U hu) v)
    (ht : t ∈ Icc 0 U) (hj : RayJet.Converges F l (Q.P (projIcc 0 U hu t)))
    (hd : Tendsto d l (𝓝 (frac t))) (hx : ∀ i, variance (F i) (d i) = (x i:ℝ))
    (j : Tag) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    Tendsto (fun i => read (drift (F i) (d i) (CutoffMoments.A b.f (x i))
      (CutoffMoments.slope b.f (x i))) (j,z,y)) l (𝓝 (read (flow Q v t) (j,z,y))) := by
  obtain ⟨_,_,_,_,hp⟩ := hv.eqn
  have hh := RayJet.covariance hj hd (nz t) (le_refl (0:ℝ)) (le_refl (0:ℝ))
  have he : Tendsto (fun i => variance (F i) (d i)) l (𝓝 (variance
      ((Q.P ∘ projIcc 0 U hu) t) (frac t))) := hh
  rw [hp.var t ht] at he
  have ht' : Tendsto x l (𝓝 (v t)) := by
    simpa [Function.comp_def,hx] using
      ((continuous_real_toNNReal.comp Complex.continuous_re).tendsto _).comp he
  obtain ⟨hA,hb⟩ := FieldPass.moments b.mono.measurable b.bound ht' (hp.pos t ht)
  exact RayJet.pass hj hd (nz t) hA hb hz hy (positive h _ hz).2 (positive h _ hy).2 j

theorem prediction (h : Pointwise s Q) (hg : Tendsto (width ∘ s) atTop atTop)
    (hv : GridSolution.Solves b.f U (Q.P ∘ projIcc 0 U hu) v)
    {t : ℝ} (ht : t ∈ Icc 0 U) (j : Tag) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    Tendsto (fun n => (pred (s n) (layer (s n) t) j z y : ℂ)) atTop
      (𝓝 (read (flow Q v t) (j,z,y))) := by
  have hm := zero_lt_one.trans_le (le_max_left (1:ℝ) (C b.a b.H (max b.W (b.B^2)) (Real.exp U)))
  choose F hF using fun n => PathExtract.build (Y:=fields (U:=U) s n) b.pos hm.le
    (fun u => (represented (s n) u.property).1) (fun u => (represented (s n) u.property).2)
  let u := projIcc 0 U hu t
  have he : (u:ℝ) = t := by simp [u,projIcc_of_mem hu ht]
  have hj := RayJet.of_real (u:=fun _ => u) b.pos hm hF Q.matchesFields (h u)
  have hd : Tendsto (fun n => RotationField.fraction (s n) u) atTop (𝓝 (frac t)) := by
    have hh := Moving.along (GridLimit.scales hg) tendsto_id (tendsto_const_nhds (x:=u))
    rw [he] at hh
    rw [he]
    exact hh
  have hl := pass h hv ht hj hd (fun n => RotationField.variance_eq (finiteMatch hF n u)) j hz hy
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  exact (RotationField.prediction (finiteMatch hF n u) j z hz y hy).trans (by rw [he])

theorem continuous (h : Pointwise s Q)
    (hv : GridSolution.Solves b.f U (Q.P ∘ projIcc 0 U hu) v)
    (j : Tag) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    ContinuousOn (fun t => read (flow Q v t) (j,z,y)) (Icc 0 U) := by
  obtain ⟨_,_,_,_,hp⟩ := hv.eqn
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let r := projIcc 0 U hu
  have hm : 0 < cap b U := zero_lt_one.trans_le (le_max_left ..)
  have hj := RayJet.of_real (l:=𝓝 t) (u:=fun i : Times U => r i) (t:=r t) b.pos hm
    (fun _ => Q.matchesFields) Q.matchesFields (fun l a _ d _ =>
      (Q.continuous l).continuousAt.tendsto.comp
        ((((show Continuous r from continuous_projIcc).comp continuous_subtypeVal).tendsto t).prodMk_nhds
          (tendsto_const_nhds (x:=(a,d)))))
  exact pass h hv t.property hj ((ActiveInterval.fracDeriv _).continuousAt.tendsto.comp
    (continuous_subtypeVal.tendsto t)) (fun i => hp.var i i.property) j hz hy

theorem equation (hQ : Starts S Q)
    (hv : GridSolution.Solves b.f U (Q.P ∘ projIcc 0 U hu) v)
    (j : Tag) (hz : 0 ≤ z) (hy : 0 ≤ y) {t : ℝ} (ht : t ∈ Icc 0 U) :
    HasDerivWithinAt (fun u => read (Q.P (projIcc 0 U hu u)) (j,z,y))
      (read (flow Q v t) (j,z,y)) (Icc 0 U) t := by
  obtain ⟨r,hr,h,he⟩ := select hQ z y
  refine FlowDerivative.primitive ht (continuous h hv j hz hy) ?_
  intro u hu'
  have hb := TypicalPath.bounded hr hu j (z,y)
  specialize he j
  simp only [atPair,abs_of_nonneg hz,abs_of_nonneg hy] at hb he
  have ho (a : ℝ) (ha : a ∈ Icc 0 U) :
      Tendsto (fun n => (obs (r n) (layer (r n) a) j z y:ℂ)) atTop
        (𝓝 (read (Q.P (projIcc 0 U hu a)) (j,z,y))) := by
    rw [(Q.matchesFields _).1 j z hz y hy,projIcc_of_mem hu ha]
    exact (Complex.continuous_ofReal.tendsto _).comp (h ⟨a,ha⟩ j z hz y hy)
  have h0 := ho 0 ⟨le_rfl,hu⟩
  simp only [layer,GridClock.zero] at h0
  exact GridPass.integral hr.grows hu' hb he h0 (ho u hu')
    (fun a ha => prediction h hr.grows hv ⟨ha.1,ha.2.trans hu'.2⟩ j hz hy)

end
end GaussianComparison.Quant.RayLimit
