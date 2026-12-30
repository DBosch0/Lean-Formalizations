import GaussianComparison.Quant.PathChoice
import GaussianComparison.Quant.TypicalPath

namespace GaussianComparison.Quant.RotationLaw
open Set Filter Topology MeasureTheory Real Rotation FieldDiscs FieldCompact GridClock
open GridFlow FeatureState HaarPath TypicalPath
noncomputable section
variable {b : Params} {U ε : ℝ}

structure Series (b : Params) where
  A : ℕ → Input b
  law : ∀ n, Measure (Mat (A n))
  haar : ∀ n, Limit.IsHaarO (A n).n (law n)
  w : ℝ
  W : ℝ
  Y : Values
  pos : 0 < w
  var : 0 < W
  grows : Tendsto (fun n => (A n).n) atTop atTop
  mass : Tendsto (fun n => Rotation.mass (A n)) atTop (𝓝 w)
  spread : Tendsto (fun n => Rotation.spread (A n)) atTop (𝓝 W)
  start : ∀ j, ∀ z ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
    Tendsto (fun n => initial (A n) j z t) atTop (𝓝 (Y j z t))

instance tag : Countable Tag := by
  let c : Tag → ℕ := fun j => match j with
    | .R => 0 | .J => 1 | .L => 2 | .B => 3 | .K => 4
  exact Function.Injective.countable (f:=c) (by intro i j; cases i <;> cases j <;> simp [c])

variable (S : Series b)
variable (extra : Pair)
abbrev Test := Option (Tag × Option (ℚ × ℚ))
def pair (q : Option (ℚ × ℚ)) := (q.map test).getD extra
def fail (U : ℝ) (n : ℕ) (j : Test) (ε : ℝ) : Set (Mat (S.A n)) :=
  let A := S.A n
  let k := index A.n U
  match j with
  | none => SpreadUniform.bad A.m A.e k ε
  | some (l,q) => {O | ∃ i ≤ k, ε < |PrefixError.error A.m A.T A.n b.f l
      |(pair extra q).1| |(pair extra q).2| i (dirs A.e O)|}

theorem anti (U : ℝ) (n : ℕ) (j : Test) : Antitone (fail S extra U n j) := by
  intro x y h O
  rcases j with _|⟨l,q⟩
  · rintro ⟨ho,i,hi,hp,hb⟩
    exact ⟨ho,i,hi,hp,h.trans_lt hb⟩
  rintro ⟨i,hi,hb⟩
  exact ⟨i,hi,h.trans_lt hb⟩

theorem vanishes (hu : 0 ≤ U) (j : Test) (he : 0 < ε) :
    Tendsto (fun n => (S.law n).real (fail S extra U n j ε)) atTop (𝓝 0) := by
  have hg := (GridClock.grows U hu).comp S.grows
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  rcases j with _|⟨l,q⟩
  · obtain ⟨D,hD⟩ := SpreadUniform.uniform (zero_lt_one.trans_le b.large) he hr (exp U)
    filter_upwards [hg.eventually (eventually_ge_atTop D)] with n hn
    exact hD hn (ratio (S.A n).pos hu) (S.A n).m (S.A n).e
      (fun x hx => by simpa [hx] using (S.A n).data.upper x) (S.haar n)
  obtain ⟨D,hD⟩ := PrefixMaximal.uniform l b.a b.H b.W b.B b.grid (exp_pos U)
    (abs_nonneg (pair extra q).1) (abs_nonneg (pair extra q).2) hr he
  filter_upwards [hg.eventually (eventually_ge_atTop D)] with n hn
  exact hD hn (ratio (S.A n).pos hu) (S.A n).e (S.A n).lower (S.A n).data (S.haar n)

theorem choose (hu : 0 ≤ U) (event : ∀ n, Set (Mat (S.A n))) (he : 0 < ε)
    (hb : ∃ᶠ n in atTop, ε ≤ (S.law n).real (event n)) :
    ∃ (φ : ℕ → ℕ) (O : ∀ n, Mat (S.A (φ n)))
      (hO : ∀ n, O n ∈ Matrix.orthogonalGroup (Fin (S.A (φ n)).n) ℝ),
      Tendsto φ atTop atTop ∧ (∀ n, O n ∈ event (φ n)) ∧
        Typical (fun n => ⟨S.A (φ n),O n,hO n⟩) U S.W S.w ∧
        ∀ j, GridLimit.Errors (fun n => (S.A (φ n)).n) U j
          (fun n i => atPair (obs (⟨S.A (φ n),O n,hO n⟩ : Sample b) i) j extra)
          (fun n i => atPair (pred (⟨S.A (φ n),O n,hO n⟩ : Sample b) i) j extra) := by
  have prob (n) := (S.haar n).prob
  let support := fun n => {O | O ∈ Matrix.orthogonalGroup (Fin (S.A n).n) ℝ}
  have hs (n) : (S.law n).real (support n)ᶜ = 0 := by
    have hh : S.law n (support n)ᶜ = 0 := (S.haar n).supp
    simp [Measure.real,hh]
  obtain ⟨φ,O,hφ,hO,h⟩ := PathChoice.choose S.law (fail S extra U) support event hs
    (fun j _ hε => vanishes S extra hu j hε) (anti S extra U) he hb
  refine ⟨φ,O,fun n => (hO n).1,hφ,fun n => (hO n).2,⟨S.grows.comp hφ,
    S.mass.comp hφ,?_,?_⟩,?_⟩
  · intro t
    have hv := S.grows.comp hφ
    have ht : Tendsto (fun n => GridClock.scale (S.A (φ n)).n t) atTop (𝓝 (exp (-t.val))) := by
      refine Metric.tendsto_nhds.mpr fun r hr => ?_
      filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat.comp hv).eventually
        (gt_mem_nhds hr)] with n hn
      exact (close (S.A (φ n)).pos t.property.1).trans_lt hn
    refine (ht.mul (S.spread.comp hφ)).congr_dist (Metric.tendsto_nhds.mpr fun r hr => ?_)
    filter_upwards [h none _ (half_pos hr)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
    apply lt_of_le_of_lt _ (half_lt_self hr)
    exact le_of_not_gt fun hh => hn ⟨(hO n).1,index _ t,GridClock.mono _ t.property.2,
      (GridClock.lt (S.A _).pos _).le,hh⟩
  · intro j q δ hd
    filter_upwards [h (some (j,some q)) δ hd] with n hn
    exact fun i hi => le_of_not_gt fun hh => hn ⟨i,hi,hh⟩
  intro j δ hd
  filter_upwards [h (some (j,none)) δ hd] with n hn
  exact fun i hi => le_of_not_gt fun hh => hn ⟨i,hi,hh⟩

end
end GaussianComparison.Quant.RotationLaw
