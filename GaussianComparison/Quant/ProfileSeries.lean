import GaussianComparison.Quant.ProfileMetric

namespace GaussianComparison.Quant.ProfileSeries
open Profile ProfileSpace ProfileMetric SpectralProfile MeasureTheory Filter Topology Set
open Rotation RotationLaw FieldDiscs GridFlow
noncomputable section
variable {a h v : ℝ} {b : Params} (c : Config b a h)
    {A : ℕ → Data a h v} {x : space a h v}

def resolvent (μ : Law a h) (z : ℝ) :=
  ∫ l, ((l:ℝ)+z)⁻¹ ∂(μ : Measure (Icc a h))

theorem finite (D : Data a h v) (z : ℝ) :
    resolvent (empirical D) z = BlockData.spec D.l (fun l => (l+z)⁻¹) := by
  unfold resolvent empirical
  simp only [ProbabilityMeasure.coe_mk,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul]
  rw [integral_finsetSum_measure (μ:=fun i => Measure.dirac (eigen D i))
    (f:=fun l : Icc a h => ((l:ℝ)+z)⁻¹) (fun i _ => integrable_dirac (by simp)),
    BlockData.spec,BlockData.avg,div_eq_inv_mul]
  simp [eigen]

theorem continuous (ha : 0 < a) {z : ℝ} (hz : 0 ≤ z) :
    Continuous (fun μ : Law a h => resolvent μ z) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun l => ((l:ℝ)+z)⁻¹,continuous_subtypeVal.add continuous_const |>.inv₀
      (fun l => (add_pos_of_pos_of_nonneg (ha.trans_le l.property.1) hz).ne')⟩ : C(Icc a h,ℝ))

def law (D : Data a h v) := Limit.haarO (Profile.dim D)
def loss (c : Config b a h) (D : Data a h v) :=
  ShiftMean.testing (input D c) (Profile.dim D)

instance prob (D : Data a h v) : IsProbabilityMeasure (law D) :=
  (Limit.isHaarO_haarO _).prob

theorem integrable (D : Data a h v) : Integrable (loss c D) (law D) :=
  (GapMoment.losses (A:=input D c) (Limit.isHaarO_haarO _) le_rfl).2

structure Represents (c : Config b a h) (A : ℕ → Data a h v)
    (x : space a h v) (S : Series b) (μ : Law a h) : Prop where
  data : S.A = fun n => input (A n) c
  risk : ∀ n t, Consistency.risk (S.law n) (ShiftMean.testing (S.A n) (S.A n).n) t =
    Consistency.risk (law (A n)) (loss c (A n)) t
  spec : ∀ j, moment j μ = x.val (.inl j)
  R : ∀ z ≥ (0:ℝ), S.Y .R z 0 = resolvent μ z
  J : ∀ q : ℚ, S.Y .J |(q:ℝ)| 0 = x.val (.inr (.inl q))
  L : ∀ q : ℚ, S.Y .L |(q:ℝ)| 0 = x.val (.inr (.inr (.inl q)))
  K : ∀ q r : ℚ, S.Y .K |(q:ℝ)| |(r:ℝ)| = x.val (.inr (.inr (.inr (q,r))))
  B : S.Y .B 0 0 = 0

theorem series (hv : 0 < v) (hd : Tendsto (Profile.dim ∘ A) atTop atTop)
    (hx : Tendsto (point ∘ A) atTop (𝓝 x)) :
    ∃ (S : Series b) (μ : Law a h), Represents c A x S μ := by
  obtain ⟨μ,ht,hm,hv'⟩ := SpectralProfile.limit hx
  obtain ⟨J,_,hJ⟩ := ProfileLimit.trace hx
  obtain ⟨L,_,hL⟩ := ProfileLimit.fit hx
  obtain ⟨K,_,hK⟩ := ProfileLimit.kernel hx
  let Y : FeatureState.Values := fun j z y => match j with
    | .R => resolvent μ z
    | .J => J z
    | .L => L z
    | .K => K (z,y)
    | .B => 0
  have spread : Tendsto (fun n => Rotation.spread (input (A n) c)) atTop
      (𝓝 (moment 2 μ - (moment 1 μ)^2)) := by
    have hh (j) := ((continuous_moment j).tendsto μ).comp ht
    simpa only [Function.comp_def,empirical_moment,ProfileMetric.spread,pow_one,BlockData.spec,id_eq]
      using (hh 2).sub ((hh 1).pow 2)
  have hi (j : Tag) (z : ℝ) (hz : 0 ≤ z) (y : ℝ) (hy : 0 ≤ y) :
      Tendsto (fun n => initial (input (A n) c) j z y) atTop (𝓝 (Y j z y)) := by
    cases j
    · simp only [ProfileMetric.first _ _ hz]
      exact (((continuous (A 0).pos hz).tendsto μ).comp ht).congr (fun n => finite (A n) z)
    · simpa only [ProfileMetric.mixed _ _ hz,abs_of_nonneg hz,Y] using
        (hJ _ isCompact_singleton).tendsto_at (mem_singleton z)
    · simpa only [ProfileMetric.training _ _ hz,abs_of_nonneg hz,Y] using
        (hL _ isCompact_singleton).tendsto_at (mem_singleton z)
    · change Tendsto (fun n => ‖(0 : E (A n))‖^2/(Profile.dim (A n):ℝ)) atTop (𝓝 0)
      simp
    simpa only [ProfileMetric.testing _ _ hz hy,abs_of_nonneg hz,abs_of_nonneg hy,Y] using
      (hK _ isCompact_singleton).tendsto_at (mem_singleton (z,y))
  let S : Series b := ⟨fun n => input (A n) c,fun n => law (A n),fun _ => Limit.isHaarO_haarO _,
    1,_,Y,zero_lt_one,hv.trans_le hv',hd,by simp [ProfileMetric.mass],spread,hi⟩
  refine ⟨S,μ,rfl,fun _ _ => rfl,hm,fun _ _ => rfl,?_,?_,?_,rfl⟩
  · intro q
    refine tendsto_nhds_unique ((hJ _ isCompact_singleton).tendsto_at (mem_singleton |(q:ℝ)|))
      (by simpa only [abs_abs,coord] using ProfileLimit.at_index hx (.inr (.inl q)))
  · intro q
    refine tendsto_nhds_unique ((hL _ isCompact_singleton).tendsto_at (mem_singleton |(q:ℝ)|))
      (by simpa only [abs_abs,coord] using ProfileLimit.at_index hx (.inr (.inr (.inl q))))
  intro q r
  refine tendsto_nhds_unique ((hK _ isCompact_singleton).tendsto_at (mem_singleton (|(q:ℝ)|,|(r:ℝ)|)))
    (by simpa only [abs_abs,coord] using ProfileLimit.at_index hx (.inr (.inr (.inr (q,r)))))


variable {c} {S : Series b} {μ : Law a h}
theorem solves (hs : Represents c A x S μ) :
    ProfileFlow.Solves b.f frac x (fun t => (ShiftMean.Y S t .K 0 0 : ℂ)) := by
  intro U hu
  obtain ⟨Q,hQ,_⟩ := FiniteTime.existsPath S hu
  obtain ⟨d,_,V,M,hV,hM,hp⟩ := Q.solution
  let r := projIcc 0 U hu
  have he (j : Tag) (z : ℝ) (hz : 0 ≤ z) (y : ℝ) (hy : 0 ≤ y) :
      read (Q.P (r 0)) (j,z,y) = S.Y j z y := by
    rw [(Q.matchesFields _).1 j z hz y hy]
    exact congrArg Complex.ofReal (hQ _ _ hz _ hy)
  refine ⟨Q.P ∘ r,d,μ,V,M,hV,zero_lt_one.trans_le hM,hp,
    ⟨hs.spec,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro z hz
    exact (he .R z hz 0 le_rfl).trans (congrArg Complex.ofReal (hs.R z hz))
  · intro q
    exact (he .J _ (abs_nonneg _) 0 le_rfl).trans (congrArg Complex.ofReal (hs.J q))
  · intro q
    exact (he .L _ (abs_nonneg _) 0 le_rfl).trans (congrArg Complex.ofReal (hs.L q))
  · intro q u
    exact (he .K _ (abs_nonneg _) _ (abs_nonneg _)).trans (congrArg Complex.ofReal (hs.K q u))
  · exact (he .B 0 le_rfl 0 le_rfl).trans (by rw [hs.B,Complex.ofReal_zero])
  · intro j t
    simp only [Function.comp_apply,(Q.matchesFields _).1 j _ (abs_nonneg _) _ (abs_nonneg _)]
    exact ⟨Complex.continuous_ofReal.comp ((Q.continuous j).comp
      (continuous_const.prodMk (continuous_abs.prodMk continuous_const))),
      Complex.continuous_ofReal.comp ((Q.continuous j).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_abs)))⟩
  have ht : (r U).val = U := by simp [r]
  have he' := (Q.matchesFields (r U)).1 .K 0 le_rfl 0 le_rfl
  rw [ShiftMean.coherent S hQ _ _ le_rfl le_rfl,ht] at he'
  simpa [FieldDiscs.read] using he'

theorem convergence (hs : Represents c A x S μ) :
    ∃ t : ℝ, Tendsto (fun n => Consistency.risk (law (A n)) (loss c (A n)) t) atTop (𝓝 0) ∧
      Tendsto (fun u => (ShiftMean.Y S u .K 0 0:ℂ)) atTop (𝓝 (t:ℂ)) := by
  have hh : b.a < b.H+1 := by
    obtain ⟨i⟩ := (A 0).ne
    exact (c.lower.symm.le.trans (((A 0).low i).trans (((A 0).high i).trans c.upper))).trans_lt
      (lt_add_one _)
  obtain ⟨t,ht,_,hr,_⟩ := (ShiftMean.terminal S hh (fun n y =>
    ((S.A n).data.upper y).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (sq_nonneg _)))).2
  exact ⟨t,hr.congr (fun n => hs.risk n t),(Complex.continuous_ofReal.tendsto _).comp ht⟩
end
end GaussianComparison.Quant.ProfileSeries
