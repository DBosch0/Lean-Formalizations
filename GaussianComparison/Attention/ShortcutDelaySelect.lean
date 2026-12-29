import GaussianComparison.Attention.ShortcutDelaySliceScores
import GaussianComparison.Attention.ShortcutSparseLift
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Finset
noncomputable section
variable {n : ℕ} {β B : ℝ}

theorem select_score_rows (p : Bool → Fin n → Prop) (I : Finset (Fin n))
    (h : 2*β*n ≤ I.card) (hp : ∀ i ∈ I, ∃ g, p g i) :
    ∃ g, ∃ J : Finset (Fin n), J.card = ⌊β*n⌋₊ ∧ ∀ i ∈ J, p g i := by
  classical
  let F := fun g => I.filter (p g)
  have hs : I ⊆ F false ∪ F true := by
    intro i hi
    obtain ⟨g,hg⟩ := hp i hi
    cases g
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hg⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hg⟩)
  have he : (I.card:ℝ) ≤ (F false).card + ((F true).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hex : ∃ g, β*n ≤ ((F g).card:ℝ) := by
    by_contra! hh
    linarith [hh true,hh false]
  obtain ⟨g,hg⟩ := hex
  obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (Nat.floor_le_of_le hg)
  exact ⟨g,J,hc,fun i hi => (mem_filter.mp (hJ hi)).2⟩

def slabCost (β B : ℝ) := 1600*B^2/β

theorem slab_room (Q : Submodule ℝ (Channel n)) (I : Finset (Fin n)) (r : ℕ)
    (hp : 0 < β) (hb : β ≤ 0.0000000001) (hn : 10 ≤ β*n)
    (hc : I.card = ⌊β*n⌋₊) (hr : 10*(max (finrank ℝ Q) r:ℝ) ≤ β*n) :
    I.Nonempty ∧ (I.card:ℝ) ≤ 0.0000000001*n ∧
    800*B^2 ≤ slabCost β B ∧
    800*B^2*n ≤ slabCost β B*((finrank ℝ (tangentSpace Q I):ℝ)-1) ∧
    4*(max (finrank ℝ Q) r:ℝ) ≤ (finrank ℝ (tangentSpace Q I):ℝ)-1 := by
  have hu : (I.card:ℝ) ≤ β*n := hc ▸ Nat.floor_le (by positivity)
  have hl : β*n < (I.card:ℝ)+1 := by rw [hc]; exact Nat.lt_floor_add_one _
  have hd : (I.card:ℝ) ≤ (finrank ℝ (tangentSpace Q I):ℝ)+finrank ℝ Q := by
    exact_mod_cast tangent_rank Q I
  have hm := le_max_left (finrank ℝ Q : ℝ) (r:ℝ)
  have hq : β*n/2 ≤ (finrank ℝ (tangentSpace Q I):ℝ)-1 := by linarith
  refine ⟨card_pos.mp (by exact_mod_cast (show (0:ℝ) < I.card by linarith)),
    hu.trans (mul_le_mul_of_nonneg_right hb (by positivity)),?_,?_,by linarith⟩
  · apply (le_div_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg B)]
  · apply le_trans _ (mul_le_mul_of_nonneg_left hq (show 0 ≤ slabCost β B by unfold slabCost; positivity))
    unfold slabCost
    field_simp
    linarith

@[fun_prop] theorem continuous_sumScore (g : Bool) (k t s y : ℝ) :
    Continuous (sumScore g k t s y) := by
  unfold sumScore scoreTerm logisticFactor
  fun_prop (disch := exact continuous_sigmoid)

@[fun_prop] theorem continuous_sumScoreD (g : Bool) (k t s y : ℝ) :
    Continuous (sumScoreD g k t s y) := by
  unfold sumScoreD scoreTermD logisticFactor logisticSlope
  fun_prop (disch := exact continuous_sigmoid)

@[fun_prop] theorem continuous_localScores (g : Bool) (k t s y : Fin n → ℝ) :
    Continuous (localScores g k t s y) := by
  unfold localScores vectorScore
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Submodule ℝ (Channel n)) (W : Submodule ℝ E) (D : Channel n →ₗ[ℝ] E)
    (b : Channel n) (τ : ℝ) (k t s y : Fin n → ℝ)

def selectedRow (g : Bool) (B : ℝ) (x : Channel n) (i : Fin n) :=
  |y i| ≤ B ∧ |x i| ≤ B ∧ exp (-(B^2)) ≤ |sumScoreD g (k i) (t i) (s i) (y i) (x i)|

def scoreEvent (B R : ℝ) (g : Bool) (J : Finset (Fin n)) : Set (Channel n) :=
  {z | (∀ i ∈ J, selectedRow k t s y g B (exposedField Q b τ z) i) ∧
    weakScore Q W D g R (localScores g k t s y (exposedField Q b τ z))}

theorem scoreEvent_measurable (B R : ℝ) (g : Bool) (J : Finset (Fin n)) :
    MeasurableSet (scoreEvent Q W D b τ k t s y B R g J) := by
  have hx : Continuous (exposedField Q b τ) := by unfold exposedField; fun_prop
  rw [scoreEvent, Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro _
    simp only [selectedRow, Set.ofPred_and]
    apply MeasurableSet.inter (isClosed_le continuous_const continuous_const).measurableSet
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet.inter
      (isClosed_le continuous_const (by fun_prop)).measurableSet
  · have hD := D.continuous_of_finiteDimensional
    unfold weakScore
    cases g <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      exact (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem score_union {X : Fin n → Example E} (h : SparseDesign X 0)
    (hD : ∀ J, ∀ q : Channel n, (∀ i ∉ J, q i = 0) → D q = differenceAdjoint X J (cutMap J q))
    (hb : 1 ≤ B) (ht : 0 < τ)
    (hd : ∀ i, |k i| ≤ 1 ∧ t i ∈ Set.Icc (0:ℝ) 1 ∧ s i ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < β) (hu : β ≤ 0.0000000001) (hn : 10 ≤ β*n)
    (hr : 10*(max (finrank ℝ Q) (finrank ℝ W):ℝ) ≤ β*n)
    {S : Set (Channel n)}
    (hm : ∀ z ∈ S, ∃ I : Finset (Fin n), 2*β*n ≤ I.card ∧
      ∀ i ∈ I, ∃ g, selectedRow k t s y g B (exposedField Q b τ z) i)
    (hs : ∀ z ∈ S, ∀ g, weakScore Q W D g (τ*exp (-2*slabCost β B))
      (localScores g k t s y (exposedField Q b τ z))) :
    (stdGaussian (Channel n)).real S ≤ exp (-5*n) := by
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith [h.many])
  let U := fun j : Bool × Finset (Fin n) => if j.2.card = ⌊β*n⌋₊ then
    scoreEvent Q W D b τ k t s y B (τ*exp (-2*slabCost β B)) j.1 j.2 else ∅
  refine le_trans ?_ (score_subset_union (μ := stdGaussian (Channel n)) hn' U ?_)
  · refine measureReal_mono ?_
    intro z hz
    obtain ⟨I,hI,hi⟩ := hm z hz
    obtain ⟨g,J,hc,hj⟩ := select_score_rows _ I hI hi
    apply Set.mem_iUnion.mpr
    refine ⟨(g,J),?_⟩
    simp only [U,hc,↓reduceIte]
    exact ⟨hj,hs z hz g⟩
  · rintro ⟨g,J⟩
    simp only [U]
    split
    next hc =>
      obtain ⟨hj,hu',ha,hk,hv⟩ := slab_room (B := B) Q J _ hp hu hn hc hr
      by_cases he : (scoreEvent Q W D b τ k t s y B (τ*exp (-2*slabCost β B)) g J).Nonempty
      · obtain ⟨z,hz⟩ := he
        exact exposed_slab Q J b τ W D (h.lower J hj hu') hn' g (hD J) k t s y hb ht
          (fun i hi => ⟨(hd i).1,(hd i).2.1,(hd i).2.2,(hz.1 i hi).1⟩) ha hk hv
          (scoreEvent_measurable _ _ _ _ _ _ _ _ _ _ _ _ _)
          (fun _ hw i hi => (hw.1 i hi).2) (fun _ hw => hw.2)
      · rw [Set.not_nonempty_iff_eq_empty.mp he,measureReal_empty]
        exact (exp_pos _).le
    next => rw [measureReal_empty]; exact (exp_pos _).le
end
end GaussianComparison.Attention.Shortcut
