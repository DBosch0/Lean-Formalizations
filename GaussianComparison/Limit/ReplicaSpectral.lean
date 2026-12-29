/- Original pair law with the energy hypothesis discharged. -/
import GaussianComparison.Limit.ReplicaBand
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank

private theorem refine_sets {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (G D : ∀ j, Set (Ω j)) (hg : ∀ j, (G j).Nonempty)
    (hm : ∀ j, MeasurableSet (G j)) (hd : ∀ j, MeasurableSet (D j))
    (hbad : ProbTo0 μ (fun j => (G j)ᶜ)) (hD : ProbTo0 μ D) :
    ∃ H : ∀ j, Set (Ω j), (∀ j, (H j).Nonempty) ∧ (∀ j, MeasurableSet (H j)) ∧
      ProbTo0 μ (fun j => (H j)ᶜ) ∧ (∀ j, H j ⊆ G j) ∧ ∀ᶠ j in atTop, H j ⊆ (D j)ᶜ := by
  classical
  let K := fun j => G j ∩ (D j)ᶜ
  have ht : ProbTo0 μ (fun j => (K j)ᶜ) := by
    unfold ProbTo0 at *
    have h := hbad.add hD
    rw [add_zero] at h
    refine squeeze_zero (fun j => measureReal_nonneg) (fun j => ?_) h
    simp only [K,compl_inter,compl_compl]
    exact measureReal_union_le _ _
  have hev : ∀ᶠ j in atTop, (K j).Nonempty := by
    unfold ProbTo0 at ht
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with j hj
    by_contra h
    simp [Set.not_nonempty_iff_eq_empty.mp h] at hj
  let H := fun j => if (K j).Nonempty then K j else G j
  refine ⟨H,fun j => ?_,fun j => ?_,?_,fun j => ?_,?_⟩
  · unfold H; split <;> first | assumption | exact hg j
  · unfold H; split
    · exact (hm j).inter (hd j).compl
    · exact hm j
  · unfold ProbTo0 at *
    exact ht.congr' (by filter_upwards [hev] with j hj; simp [H,hj])
  · unfold H; split
    · exact inter_subset_left
    · exact Set.Subset.rfl
  · filter_upwards [hev] with j hj
    rw [show H j = K j from ite_eq_left hj]
    exact inter_subset_right

set_option maxHeartbeats 800000 in
/-- Both original endpoint limits assuming only spectral control and scalar identities.
The spectral hypothesis must work for any deterministic shrinking energy window. -/
theorem original_spectral_limits {dimB : ℕ → ℕ} (growth : Tendsto dimB atTop atTop) (n m : ℕ → ℕ) (r : ℕ → ℝ) {γ α β l A B : ℝ} (T : Test)
    (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < β)
    (hA : A ∈ Icc (0:ℝ) 1) (hB : B ∈ Icc (0:ℝ) 1) (hAB : A = l*B/sq α γ)
    (scale : (sq α γ-l) / √(sq α γ) = 1/(α*kstar α γ))
    (hn : ∀ j, 0 < n j) (hr : ∀ j, 0 < r j)
    (hsize : ∀ j, r j * (↑(dimB j+1 : ℕ):ℝ) = n j) (hr' : Tendsto r atTop (𝓝 α))
    (hM : ∀ j, Mcode γ (dimB j+1) = m j+1)
    (G : ∀ j, Set (Mat (n j) (dimB j+1))) (hg : ∀ j, (G j).Nonempty)
    (hm : ∀ j, MeasurableSet (G j))
    (hbad : ProbTo0 (fun j => Xlaw (n j) (dimB j+1)) (fun j => (G j)ᶜ))
    (hs : ∀ X : ∀ j, Mat (n j) (dimB j+1), (∀ j, X j ∈ G j) →
      ∀ d : ℕ → ℝ, (∀ j, 0 < d j) → Tendsto d atTop (𝓝 0) →
      ∃ (s : Band dimB) (L U : ℝ), 0 < L ∧ B = 1-s.h ∧
      (∀ j, s.l j = dW (r j) (X j) (s.o j)) ∧
      (∀ j, s.d j = fun i => dW (r j) (X j) ((s.o j).succAbove i)) ∧
      (∀ j i, s.l j ≤ dW (r j) (X j) i) ∧ (∀ j i, dW (r j) (X j) i ∈ Icc L U) ∧
      Tendsto s.l atTop (𝓝 l) ∧ (∀ j, s.b j = (√(sq α γ)-d j)^2) ∧
      (∀ j, s.c j = (√(sq α γ)+d j)^2)) :
    Tendsto (fun j => orig0 γ β (n j) (dimB j+1) fun _ _ i k => if i = k then 1 else 0)
      atTop (𝓝 (1 - kstar α γ/β)) ∧
    Tendsto (fun j => joint T γ β (n j) (dimB j+1) /
      (1 - orig0 γ β (n j) (dimB j+1) fun _ _ i k => if i = k then 1 else 0))
      atTop (𝓝 (target T.F A B)) := by
  have ha : 0 < α := by linarith
  have hk := (hier_opt hα hγ).2.2.2.1
  have hq := (wm_pos hα).trans (sq_spec hα hγ).1.1
  have hz : Sizes α n (fun j => dimB j+1) :=
    ⟨fun j => ⟨hn j,Nat.succ_pos _⟩,(tendsto_add_atTop_nat 1).comp growth,hr'.congr (fun j => by
      exact (eq_div_iff (by positivity)).mpr (hsize j))⟩
  obtain ⟨d,hd,ht,hD⟩ := shrinking_window hα hγ hb hz
  obtain ⟨H,hg',hm',hbad',hsub,hev⟩ := refine_sets _ G _ hg hm
    (fun j => measurableSet_le measurable_const (spill_meas ..)) hbad hD
  have key : ∀ X : ∀ j, Mat (n j) (dimB j+1), (∀ j, X j ∈ H j) →
      ∃ (s : Band dimB) (L U : ℝ), 0 < L ∧ B = 1-s.h ∧
      (∀ j, s.l j = dW (r j) (X j) (s.o j)) ∧
      (∀ j, s.d j = fun i => dW (r j) (X j) ((s.o j).succAbove i)) ∧
      (∀ j i, s.l j ≤ dW (r j) (X j) i) ∧ (∀ j i, dW (r j) (X j) i ∈ Icc L U) ∧
      Tendsto s.l atTop (𝓝 l) ∧ Tendsto s.b atTop (𝓝 (sq α γ)) ∧ Tendsto s.c atTop (𝓝 (sq α γ)) ∧
      Tendsto (fun j => ((m j:ℝ)+1) * s.test j (mix (m j) β (X j) 1) (s.inside j)ᶜ)
        atTop (𝓝 0) := by
    intro X hx
    obtain ⟨s,L,U,hL,hsB,hl,he,hmin,bounds,hbot,h₁,h₂⟩ :=
      hs X (fun j => hsub j (hx j)) d hd ht
    refine ⟨s,L,U,hL,hsB,hl,he,hmin,bounds,hbot,?_,?_,?_⟩
    · simp_rw [show s.b = _ from funext h₁]
      simpa [sq_sqrt hq.le] using (ht.const_sub (√(sq α γ))).pow 2
    · simp_rw [show s.c = _ from funext h₂]
      simpa [sq_sqrt hq.le] using (ht.const_add (√(sq α γ))).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [ht.eventually (gt_mem_nhds (sqrt_pos.mpr hq))] with j hj
      rw [← spill_ray s (hd j) hj.le (hk.trans hb).le (hn j) (hr j) (hsize j) (X j)
        (hl j) (he j) (h₁ j) (h₂ j)]
      exact (spill_box ..).1
    · filter_upwards [hev,ht.eventually (gt_mem_nhds (sqrt_pos.mpr hq))] with j hj hj'
      rw [← spill_ray s (hd j) hj'.le (hk.trans hb).le (hn j) (hr j) (hsize j) (X j)
        (hl j) (he j) (h₁ j) (h₂ j),← hM j]
      exact (lt_of_not_ge (hj (hx j))).le
  refine ⟨orig_limit n m r ha hk hb hq scale hn hr hsize hr' hM H hg' hm' hbad' ?_,
    orig_joint_limit n m r T hA hB hAB ha hk hb hq scale hn hr hsize hr' hM H hg' hm' hbad' key⟩
  intro X hx
  obtain ⟨s,L,U,hL,_,h⟩ := key X hx
  exact ⟨s,L,U,hL,h⟩
end GaussianComparison.Limit.Replica
