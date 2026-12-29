import GaussianComparison.Attention.ShortcutBulkTransfer
import GaussianComparison.Attention.ShortcutJointMargins

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def RobustBulk (v : E) (d r : ℝ) (X : TrainingPairs E n) :=
  ∀ w, ⟪v,w⟫_ℝ = 0 → ∀ (b : Fin n → Bool), sparseMask b → ∀ q : Fin n → ℝ,
    (∀ i, q i ≤ if b i then 0.5*fieldEnergy (readPair w (X i))
      else blockForm (readPair v (X i)) (readPair w (X i))) →
    (1-2*r)*‖w‖^2 + (n:ℝ)⁻¹*∑ i, 2*gramWeight d (X i)*q i ≤ 1.05241*‖w‖^2

theorem robust_bulk {v : E} {d r : ℝ} {X : TrainingPairs E n} (hn : 0 < n)
    (hx : X ∉ largeBulk v n) (hr : 1-2*r ≤ 0.9951)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2) : RobustBulk v d r X := by
  intro w hw b hb q hq
  have hi (i : Fin n) : 2*gramWeight d (X i)*q i ≤
      1.001*bulkCost (readPair v (X i)) (b i) (readPair w (X i)) := by
    obtain ⟨ha,hc⟩ := abs_le.mp (hg i)
    obtain ⟨hl,_,_⟩ := edge_lambda_range (readPair v (X i))
    have hp : 0 ≤ topWeight (readPair v (X i)) := hl
    apply le_trans (mul_le_mul_of_nonneg_left ((hq i).trans ?_)
      (show 0 ≤ 2*gramWeight d (X i) by linarith))
    · exact mul_le_mul_of_nonneg_right (by linarith)
        (by unfold bulkCost fieldEnergy; split <;> positivity)
    · unfold bulkCost
      split
      · exact le_rfl
      · exact top_dominates _ _
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum] at ht
  rw [← le_sub_iff_add_le',← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  linarith only [ht,bulk_control hx hw hb,
    mul_le_mul_of_nonneg_right hr (show 0 ≤ ‖w‖^2*n by positivity),
    show 0 ≤ ‖w‖^2*n by positivity]

theorem RobustBulk.upper {v : E} {d r : ℝ} {X : TrainingPairs E n} (h : RobustBulk v d r X) :
    UpperBulk (linearStep (sampleDesign v d X) r 0) v := by
  intro w hw
  change ⟪offOperator v d r X w,w⟫_ℝ ≤ _
  rw [off_exact_form]
  have hb : sparseMask (fun _ : Fin n => false) := by simp [sparseMask]; positivity
  exact (h w hw _ hb _ (fun _ => le_rfl)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {v : ∀ d, F d}

theorem gaussian_robust_bulk {α : ℝ} (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (he : (∫ z, edgeFunction true z ∂axisLaw2) < 0.024649) :
    ∀ᶠ x in trainingFilter F N, RobustBulk (v x.1) x.1 (0.01/((N x.1:ℝ)/x.1)) x.2 := by
  have hα : 0 < α := by linarith
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have ht := (tendsto_const_nhds (x := (0.01:ℝ))).div hN hα.ne'
  have hr : 0.00245 < 0.01/α := (lt_div_iff₀ hα).mpr (by linarith)
  filter_upwards [gaussian_bulk_transfer ha hd hv hN he,
    training_gram hd hα hN (show (0:ℝ) < 0.001 by norm_num) (by norm_num),
    hi.eventually ((positive_sample_limit hα hN).eventually (eventually_gt_atTop 0)),
    hi.eventually (ht.eventually (lt_mem_nhds hr))] with x hx hg hn hh
  change 0.00245 < 0.01/((N x.1:ℝ)/x.1) at hh
  exact robust_bulk hn hx (by linarith) hg

end
end GaussianComparison.Attention.Shortcut
