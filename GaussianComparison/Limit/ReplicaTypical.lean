/- Measurable spectral sets from the two edge inputs. -/
import GaussianComparison.Limit.ReplicaEdge
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank

/-- Diagonalise countably many estimates, taking measurable hulls of the bad events. -/
theorem diagonal_sets {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (P : ℕ → ∀ j, Ω j → Prop) (h : ∀ k, ProbTo0 μ (fun j => {x | ¬ P k j x})) :
    ∃ (K : ℕ → ℕ) (G : ∀ j, Set (Ω j)), Tendsto K atTop atTop ∧
      (∀ j, MeasurableSet (G j)) ∧ ProbTo0 μ (fun j => (G j)ᶜ) ∧
      ∀ᶠ j in atTop, (G j).Nonempty ∧ ∀ x ∈ G j, P (K j) j x := by
  classical
  let D := fun k j => {x | ¬ P k j x}
  let Q := fun j k => (μ j).real (D k j) < 1 / ((k:ℝ)+1)
  have he (k) : ∀ᶠ j in atTop, Q j k :=
    (show Tendsto _ _ _ from h k).eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/((k:ℝ)+1)))
  let K := fun j => Nat.findGreatest (Q j) j
  have ht : Tendsto K atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k,he k] with j hj hj' using Nat.le_findGreatest hj hj'
  have hq : ∀ᶠ j in atTop, Q j (K j) := by
    filter_upwards [he 0] with j hj using Nat.findGreatest_spec (Nat.zero_le _) hj
  let G := fun j => (toMeasurable (μ j) (D (K j) j))ᶜ
  have hg (j) : (μ j).real (G j)ᶜ = (μ j).real (D (K j) j) := by
    simp [G,measureReal_def,measure_toMeasurable]
  have hb : ProbTo0 μ (fun j => (G j)ᶜ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht)
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hq] with j hj
    rw [hg]; exact hj.le
  refine ⟨K,G,ht,fun j => (measurableSet_toMeasurable ..).compl,hb,?_⟩
  unfold ProbTo0 at hb
  filter_upwards [hb.eventually (gt_mem_nhds zero_lt_one)] with j hj
  constructor
  · by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn] at hj
  · exact fun x hx => Classical.byContradiction fun hn => hx (subset_toMeasurable (μ j) (D (K j) j) hn)

def edgeData {n j : ℕ} (α : ℝ) (k : ℕ) (X : Mat n (j+1)) :=
  ∃ o : Fin (j+1),
    (∀ i, dW α X i ∈ Icc (wm α/2) (wp α + 1)) ∧
    (∀ i, dW α X o ≤ dW α X i) ∧
    |dW α X o - wm α| ≤ 1/((k:ℝ)+1) ∧
    (∀ i, i ≠ o → dW α X o + ((k:ℝ)+1)*log (↑(j+1 : ℕ):ℝ)/(↑(j+1 : ℕ):ℝ) ≤ dW α X i) ∧
    |(↑(j+1 : ℕ):ℝ)⁻¹ * ∑ i, 1/(dW α X (o.succAbove i)-dW α X o) -
      mpG α (wm α)| ≤ 1/((k:ℝ)+1)

theorem edge_data {α : ℝ} {n dimB : ℕ → ℕ} (ha : 1 < α) (hs : Sizes α n (fun j => dimB j+1))
    (hg : EdgeGap α n (fun j => dimB j+1)) (hi : EdgeStieltjes α n (fun j => dimB j+1)) (k : ℕ) :
    ProbTo0 (fun j => Xlaw (n j) (dimB j+1)) (fun _ => {X | ¬ edgeData α k X}) := by
  have ha0 : 0 < α := by linarith
  let δ := min (wm α/2) (1/((k:ℝ)+1))
  have hw := wm_pos ha
  have hd : 0 < δ := by unfold δ; positivity
  have hdw : δ ≤ wm α/2 := min_le_left _ _
  have hdk : δ ≤ 1/((k:ℝ)+1) := min_le_right _ _
  have hn := exists_eig_near ha hs ⟨le_rfl,((wm_lt_one ha).trans (one_lt_wp ha)).le⟩ hd
    (by linarith : δ ≤ wm α)
  have hall := probTo0_union (probTo0_union (hg (k+1) (by positivity)) (hi δ hd))
    (probTo0_union hn (probTo0_union (edge_low ha hs hd) (edge_up ha hs one_pos)))
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono ?_) hall
  intro X hx
  by_contra h
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at h
  obtain ⟨⟨⟨o,ho⟩,ht⟩,⟨i,hi'⟩,hl,hu⟩ := h
  have hmin (a) : dW α X o ≤ dW α X a := by
    by_cases h : a = o
    · exact h ▸ le_rfl
    have hlog : 0 ≤ log (↑(dimB j+1 : ℕ):ℝ) := log_nonneg (by simp)
    exact (le_add_of_nonneg_right (by positivity)).trans (ho a h)
  have hlo (a) : wm α - δ ≤ dW α X a := by
    rw [cntX_eq,Finset.card_eq_zero,Finset.filter_eq_empty_iff] at hl
    have h := not_le.mp (hl (mem_univ a))
    rw [dW,le_div_iff₀ ha0]; linarith
  apply hx
  refine ⟨o,fun a => ⟨by linarith [hlo a],?_⟩,hmin,?_,ho,?_⟩
  · have hf : (univ.filter fun a => Ridge.eig X a ≤ α * (wp α + 1)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [← cntX_eq,hu,Fintype.card_fin]
    have h := (mem_filter.mp (hf.symm ▸ mem_univ a : a ∈
      univ.filter fun a => Ridge.eig X a ≤ α * (wp α + 1))).2
    rw [dW,div_le_iff₀ ha0,mul_comm]; exact h
  · exact (abs_le.mpr ⟨by linarith [hlo o],by linarith [hmin i,(abs_le.mp hi').2]⟩).trans hdk
  · apply le_trans _ hdk
    apply le_of_not_gt
    intro h
    apply ht
    refine ⟨o,hmin,?_⟩
    rw [sum_filter_ne]; exact h

theorem identity_eig {p : ℕ} (i : Fin p) : dW 1 (1 : Mat p p) i = 1 := by
  rw [dW,div_one]
  have h := (Matrix.isHermitian_conjTranspose_mul_self (1 : Mat p p)).eigenvalues_mem_spectrum_real i
  change Ridge.eig (1 : Mat p p) i ∈ spectrum ℝ (Matrix.conjTranspose (1 : Mat p p) * 1) at h
  rw [Matrix.conjTranspose_one,mul_one,spectrum.mem_iff] at h
  by_contra hn
  apply h
  rw [← map_one (algebraMap ℝ (Mat p p)),← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map _
end GaussianComparison.Limit.Replica
