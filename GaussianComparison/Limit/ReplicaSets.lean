/- Finite aspect ratios and a harmless finite prefix for the original code. -/
import GaussianComparison.Limit.ReplicaTypical
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank

def aspect (n j : ℕ) := (n:ℝ) / (↑(j+1 : ℕ):ℝ)
theorem aspect_pos {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 < aspect n j := by
  unfold aspect; positivity

theorem scale_eig {n p : ℕ} {α : ℝ} (ha : 0 < α) (r : ℝ) (X : Mat n p) (i : Fin p) :
    dW r X i = α/r * dW α X i := by
  unfold dW; by_cases h : r = 0
  · simp [h]
  field_simp

theorem typical_sets {α : ℝ} {n dimB : ℕ → ℕ} (ha : 1 < α) (hs : Sizes α n (fun j => dimB j+1))
    (hg : EdgeGap α n (fun j => dimB j+1)) (hi : EdgeStieltjes α n (fun j => dimB j+1)) :
    ∃ (N K : ℕ → ℕ) (H : ∀ j, Set (Mat (N j) (dimB j+1))),
      (∀ j, 0 < N j) ∧ (∀ᶠ j in atTop, N j = n j) ∧ Tendsto K atTop atTop ∧
      (∀ j, (H j).Nonempty) ∧ (∀ j, MeasurableSet (H j)) ∧
      ProbTo0 (fun j => Xlaw (N j) (dimB j+1)) (fun j => (H j)ᶜ) ∧
      (∀ j, ∀ X ∈ H j, ∀ i, dW (aspect (N j) (dimB j)) X i ∈
        Icc (min 1 (wm α/4)) (max 1 (2*(wp α+1)))) ∧
      ∀ᶠ j in atTop, ∀ X ∈ H j, edgeData α (K j) X := by
  classical
  have ha0 : 0 < α := by linarith
  obtain ⟨K,G,hK,hm,hbad,hev⟩ := diagonal_sets _ (fun k _ X => edgeData α k X)
    (edge_data ha hs hg hi)
  have ht : Tendsto (fun j => α / aspect (n j) (dimB j)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := α)).div hs.ratio ha0.ne'
    rw [div_self ha0.ne'] at h
    exact h
  let Q := fun j => (G j).Nonempty ∧ (∀ X ∈ G j, edgeData α (K j) X) ∧
    1/2 ≤ α / aspect (n j) (dimB j) ∧ α / aspect (n j) (dimB j) ≤ 2
  have hQ : ∀ᶠ j in atTop, Q j := by
    filter_upwards [hev,ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
      ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with j h1 h2 h3
    exact ⟨h1.1,h1.2,h2.le,h3.le⟩
  have exists_j (j) : ∃ (a : ℕ) (S : Set (Mat a (dimB j+1))), 0 < a ∧ S.Nonempty ∧
      MeasurableSet S ∧ (∀ X ∈ S, ∀ i, dW (aspect a (dimB j)) X i ∈
        Icc (min 1 (wm α/4)) (max 1 (2*(wp α+1)))) ∧
      (Q j → a = n j ∧ (Xlaw a (dimB j+1)).real Sᶜ = (Xlaw (n j) (dimB j+1)).real (G j)ᶜ ∧
        ∀ X ∈ S, edgeData α (K j) X) := by
    by_cases h : Q j
    · refine ⟨n j,G j,(hs.pos j).1,h.1,hm j,?_,fun _ => ⟨rfl,rfl,h.2.1⟩⟩
      intro X hx i
      obtain ⟨o,hb,_⟩ := h.2.1 X hx
      rw [scale_eig ha0]
      have h0 := wm_pos ha
      obtain ⟨hl,hu⟩ := hb i
      obtain ⟨h1,h2⟩ := h.2.2
      refine ⟨(min_le_right _ _).trans ?_,le_trans ?_ (le_max_right _ _)⟩ <;>
        nlinarith [show 0 ≤ dW α X i by linarith]
    · refine ⟨dimB j+1,{1},Nat.succ_pos _,Set.singleton_nonempty _,measurableSet_singleton _,?_,
        fun hj => (h hj).elim⟩
      rintro X rfl' i
      rw [Set.mem_singleton_iff.mp rfl',aspect,div_self (by positivity),identity_eig]
      exact ⟨min_le_left _ _,le_max_left _ _⟩
  choose N H hp hne hm' hb hgood using exists_j
  refine ⟨N,K,H,hp,hQ.mono (fun j hj => (hgood j hj).1),hK,hne,hm',?_,hb,
    hQ.mono (fun j hj => (hgood j hj).2.2)⟩
  unfold ProbTo0 at *
  exact hbad.congr' (hQ.mono fun j hj => (hgood j hj).2.1.symm)
end GaussianComparison.Limit.Replica
