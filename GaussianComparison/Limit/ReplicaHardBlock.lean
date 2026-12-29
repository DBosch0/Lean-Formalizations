/- Exact failure event under the conditional law of two distinct hard leaves. -/
import GaussianComparison.Limit.ReplicaHardLeaves
import GaussianComparison.Limit.ReplicaHardIndex
import GaussianComparison.Limit.ReplicaBlock
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
variable {n p m : ℕ} [Nonempty (Fin m)]

def badWins (B τ ε : ℝ) (a : Fin m → ℝ) (C : Code p m) :=
  (fun z : (Fin p → ℝ) × (Fin p → ℝ) =>
    (winner (scores a (bulkField τ C) z.1),winner (scores a (bulkField τ C) z.2))) ⁻¹'
    {ij | ij.1 = ij.2 ∨ 3*ε < |gR0 C ij.1 ij.2-(√B)^2|}

theorem badWins_meas (B τ ε : ℝ) (a : Fin m → ℝ) (C : Code p m) :
    MeasurableSet (badWins B τ ε a C) := by
  have hm : Measurable (scores a (bulkField τ C)) := by unfold scores field dotProduct; fun_prop
  exact (Set.to_countable _).measurableSet.preimage
    (((winner_meas.comp hm).comp measurable_fst).prodMk ((winner_meas.comp hm).comp measurable_snd))

theorem winner_pair (B τ k ε : ℝ) (a : Fin m → ℝ) (C : Code p m) :
    let μ := hardTilt a (bulkField τ C) k
    (μ.prod μ).real (badWins B τ ε a C) = hardError B τ k ε a C := by
  intro μ
  let u := bulkField τ C
  have : IsProbabilityMeasure μ := hard_prob a u k
  have hi (i) : Integrable (takes a u i) μ := by
    refine (integrable_const (1:ℝ)).mono' (takes_meas ..).aestronglyMeasurable ?_
    filter_upwards with g
    unfold takes; split <;> simp
  let f := fun i j (z : (Fin p → ℝ) × (Fin p → ℝ)) =>
    if i = j ∨ 3*ε < |gR0 C i j-(√B)^2| then takes a u i z.1 * takes a u j z.2 else 0
  have hf (i j) : Integrable (f i j) (μ.prod μ) := by
    unfold f
    split
    · exact (hi i).mul_prod (hi j)
    exact integrable_const _
  have hs : (badWins B τ ε a C).indicator (1 : ((Fin p → ℝ) × (Fin p → ℝ)) → ℝ) = fun z => ∑ i, ∑ j, f i j z := by
    funext z
    rw [Finset.sum_eq_single (winner (scores a u z.1))]
    · rw [Finset.sum_eq_single (winner (scores a u z.2))]
      · simp [Set.indicator,badWins,f,takes,u]
        split
        · exact ite_eq_left (by assumption)
        · exact ite_eq_right (by assumption)
      · intro j _ hj; simp [f,takes,Ne.symm hj]
      · simp
    · intro i _ hi'; simp [f,takes,Ne.symm hi']
    · simp
  rw [← integral_indicator_one (badWins_meas ..),hs,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  unfold hardError repeatsOrFar
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hf i j)]
  apply sum_congr rfl
  intro j _
  unfold f
  split
  · rw [integral_prod_mul]
    exact congrArg₂ (· * ·) (hard_selected a u k i) (hard_selected a u k j)
  simp

private theorem pair_rect {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (X × X)} {T : Set (Y × Y)} (hs : MeasurableSet S) (ht : MeasurableSet T) :
    ((μ.prod ν).prod (μ.prod ν)).real {z | (z.1.1,z.2.1) ∈ S ∧ (z.1.2,z.2.2) ∈ T} =
    (μ.prod μ).real S * (ν.prod ν).real T := by
  have h := pair_prod (μ := μ) (ν := ν) (f := S.indicator (1 : X × X → ℝ))
    (g := T.indicator (1 : Y × Y → ℝ)) (measurable_const.indicator hs)
    (measurable_const.indicator ht) (fun z => by rw [Set.indicator]; split <;> simp)
    (fun z => by rw [Set.indicator]; split <;> simp)
  rw [integral_indicator_one hs,integral_indicator_one ht] at h
  rw [← integral_indicator_one (show MeasurableSet
    {z : (X × Y) × (X × Y) | (z.1.1,z.2.1) ∈ S ∧ (z.1.2,z.2.2) ∈ T} from
    (hs.preimage (measurable_fst.fst.prodMk measurable_snd.fst)).inter
      (ht.preimage (measurable_fst.snd.prodMk measurable_snd.snd)))]
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with z
  by_cases hx : (z.1.1,z.2.1) ∈ S <;> simp [Set.indicator,hx]
  split <;> split <;> first | rfl | tauto

def hardSuccess (A B τ ε : ℝ) (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m) :=
  {z : ((Fin n → ℝ) × (Fin p → ℝ)) × ((Fin n → ℝ) × (Fin p → ℝ)) |
    (z.1.1,z.2.1) ∈ {y | ε ≤ |rawCos B x y-A|}ᶜ ∧
    (z.1.2,z.2.2) ∈ (badWins B τ (ε/3) (bias A g C) C)ᶜ}

def hardBlockError (α k β A B τ ε : ℝ) (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m) :=
  let P := hardDistinct α k β A B τ x g C
  1 - (P (hardSuccess A B τ ε x g C) / P Set.univ).toReal

theorem hard_block_formula {α k β : ℝ} (hn : 0 < n) (hk : 0 < k) (hb : k < β)
    (A B τ ε : ℝ) (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m) :
    hardBlockError α k β A B τ ε x g C =
      1 - (1-rawFail k A B ε x)*(1-hardError B τ (k*√α) (ε/3) (bias A g C) C) := by
  let μ := rawLaw k B x
  let ν := hardTilt (bias A g C) (bulkField τ C) (k*√α)
  have : IsProbabilityMeasure μ := raw_prob hk B x
  have : IsProbabilityMeasure ν := hard_prob ..
  have hm : MeasurableSet {y | ε ≤ |rawCos B x y-A|} :=
    measurableSet_le measurable_const ((raw_meas B x).sub measurable_const).abs
  have hr := badWins_meas B τ (ε/3) (bias A g C) C
  have hs : MeasurableSet (hardSuccess A B τ ε x g C) :=
    (hm.compl.preimage (measurable_fst.fst.prodMk measurable_snd.fst)).inter
      (hr.compl.preimage (measurable_fst.snd.prodMk measurable_snd.snd))
  dsimp only [hardBlockError]
  rw [(hard_conditioned (α:=α) hn hk hb A B τ x g C hs).2]
  change 1 - ((μ.prod ν).prod (μ.prod ν)).real (hardSuccess A B τ ε x g C) = _
  rw [hardSuccess,pair_rect hm.compl hr.compl,measureReal_compl hm,measureReal_compl hr,
    probReal_univ,probReal_univ]
  unfold ν
  rw [winner_pair]
  rfl
end GaussianComparison.Limit.Replica
