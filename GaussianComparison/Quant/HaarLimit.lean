import GaussianComparison.Quant.ShiftMean

/-! The real equations, compact convergence, uniqueness and the two terminal rates. -/
namespace GaussianComparison.Quant.HaarLimit
open Filter Topology MeasureTheory Set Rotation RotationLaw GridFlow FieldDiscs
open FiniteTime ShiftMean ShiftUnique
open scoped NNReal
noncomputable section
variable {b : Params} {U : ℝ} {hu : 0 ≤ U}

theorem nearest {grid : Finset ℝ} {rd : ℝ → ℝ} (mem : ∀ x, rd x ∈ grid)
    (best : ∀ x, ∀ a ∈ grid, |rd x-x| ≤ |a-x|) : Monotone rd := by
  intro x y h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  by_contra! he
  have h1 := sq_le_sq.mpr (best x _ (mem y))
  have h2 := sq_le_sq.mpr (best y _ (mem x))
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr he)]

theorem finiteRange {grid : Finset ℝ} {rd : ℝ → ℝ} (mem : ∀ x, rd x ∈ grid)
    (gap : ∀ a ∈ grid, a ≠ 0) : ∃ B c : ℝ, 0 < c ∧ (∀ x, |rd x| ≤ B) ∧ ∀ x, c ≤ rd x ^ 2 := by
  have h : grid.Nonempty := ⟨_,mem 0⟩
  obtain ⟨u,_,h1⟩ := Finset.exists_max_image grid (fun a => |a|) h
  obtain ⟨v,hv,h2⟩ := Finset.exists_min_image grid (fun a => a^2) h
  exact ⟨_,_,sq_pos_of_ne_zero (gap _ hv),fun x => h1 _ (mem x),fun x => h2 _ (mem x)⟩

variable (S : Series b)

theorem fixed : S.Y .B 0 0 = 0 := by
  refine tendsto_nhds_unique (S.start .B 0 le_rfl 0 le_rfl)
    (tendsto_const_nhds.congr fun n => ?_)
  change 0 = ‖(S.A n).m.q‖^2 / (S.A n).n
  simp [(S.A n).data.init]

def Canonical (hu : 0 ≤ U) (Q : TypicalPath.Limit b U hu) :=
  Starts S Q ∧ Uniform S Q ∧
  (∀ t : Times U, ∀ j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), Q.Y t j z y = Y S t j z y) ∧
  (∀ t : Times U, ∀ z ≥ (0:ℝ), 1/(b.H+z) ≤ ((Q.P t).R z).re) ∧
  (∃ v, GridSolution.Solves b.f U (Q.P ∘ projIcc 0 U hu) v ∧
    ∀ j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), ∀ t ∈ Icc 0 U,
    HasDerivWithinAt (fun u => read (Q.P (projIcc 0 U hu u)) (j,z,y))
      (read (RayLimit.flow Q v t) (j,z,y)) (Icc 0 U) t) ∧
  ∀ P v, GridSolution.Solves b.f U P v →
    (∀ j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), read (P 0) (j,z,y) = S.Y j z y) →
    ∀ t ∈ Icc 0 U, ∀ j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), read (P t) (j,z,y) = Y S t j z y

theorem interval (hu : 0 ≤ U) : ∃ Q, Canonical S hu Q := by
  obtain ⟨Q,hQ,hc⟩ := existsPath S hu
  obtain ⟨v,hv⟩ := Q.solution
  obtain ⟨_,_,hs,_⟩ := RayLimit.select hQ 0 0
  refine ⟨Q,hQ,hc,fun t j _ hz _ hy => coherent S hQ t j hz hy,
    fun t _ hz => (RayLimit.positive hs t hz).1,
    ⟨v,hv,fun j _ hz _ hy _ ht => RayLimit.equation hQ hv j hz hy ht⟩,?_⟩
  intro P u hp hi t ht j z hz y hy
  obtain ⟨r,M,hr,hm,h1⟩ := hp.eqn
  obtain ⟨s,N,hs,hn,h2⟩ := hv.eqn
  have hM := hm.trans (le_max_left M N)
  have hh := globalUnique
    (ProfileFlow.shrink h1 (min_le_left r s) (le_max_left M N))
    (ProfileFlow.shrink h2 (min_le_right r s) (le_max_right M N)) hp.along hv.along
    (lt_min hr hs) (zero_lt_one.trans_le hM) b.mono.measurable b.bound
    (fun a _ => (ActiveInterval.fracDeriv a).continuousAt.continuousWithinAt)
    (fun a _ => nz a) (fun _ h => (ActiveInterval.fracBound h).2.trans hM)
    (fun l a ha _ d hd _ => by
      rw [Function.comp_apply,(Q.matchesFields _).1 _ _ ha.le _ hd.le,hQ _ _ ha.le _ hd.le]
      exact hi _ _ ha.le _ hd.le) t ht j hz hy
  rw [hh,Function.comp_apply,(Q.matchesFields _).1 _ _ hz _ hy,coherent S hQ _ _ hz hy,
    projIcc_of_mem hu ht]

theorem shift {h : ℝ} (hh : b.a < h) (hb : ∀ n x, (S.A n).m.H x x ≤ h*‖x‖^2) :
    S.Y .B 0 0 = 0 ∧ (∀ U, ∀ hu : 0 ≤ U, ∃ Q, Canonical S hu Q) ∧
    Terminal S .L (fun n => training (S.A n) (S.A n).n) (GapRate.cost b h) (b.a/h) ∧
    Terminal S .K (fun n => testing (S.A n) (S.A n).n)
      (2*Gap.C b*b.H/Real.sqrt b.a * Real.sqrt (GapRate.cost b h)) (b.a/h/2) :=
  ⟨fixed S,fun _ => interval S,terminal S hh hb⟩
end
end GaussianComparison.Quant.HaarLimit
