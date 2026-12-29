import GaussianComparison.Attention.ShortcutWitness
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n K T N J : ℕ} {X : Fin n → Example E} {u v h : E} {r : ℝ} {p s : Bool}

def SingleWitness (X : Fin n → Example E) (r : ℝ) (u v h : E) (K T N : ℕ) (p s : Bool) :=
  ∃ b : BallTrace E, K ≤ N ∧ T ≤ N ∧ h ∈ closedBall (b.center 0) (b.rad 0) ∧
    b.Valid (fun i => update X r (switchGate u K i)) N ∧ b.Hit u v p T ∧
    b.Finish N (update X r u) u v s

def SwitchResult (X : Fin n → Example E) (r : ℝ) (u v h : E) (K T : ℕ) (p s : Bool) :=
  let w := switchRun X r u h K
  ReachesRadius (fun i => ‖w i‖) 0.1 T ∧ ranked u v p (w T) ∧
    RankedLimit (update X r u) u v s w

def TailWitness (X : Fin n → Example E) (r : ℝ) (u v h : E) (J N : ℕ) :=
  ∃ b a : BallTrace E, h ∈ closedBall (b.center 0) (b.rad 0) ∧
    b.Valid (fun _ => update X r 0) J ∧ b.center J = a.center 0 ∧ b.rad J ≤ a.rad 0 ∧
    (∃ y e q B, EndCheck (update X r 0) (a.center 0) y (a.rad 0) e q B) ∧
    a.Valid (fun _ => update X r u) N ∧ a.Finish N (update X r u) u v true

theorem restored_step (X : Fin n → Example E) (r : ℝ) (u h : E) {i : ℕ} (hi : K ≤ i) :
    switchRun X r u h K (i+1) = update X r u (switchRun X r u h K i) := by
  rw [switchRun,switchGate,ite_eq_right (not_lt.mpr hi)]

theorem SingleWitness.sound [CompleteSpace E] (hc : SingleWitness X r u v h K T N p s)
    (ha : Axes u v) : SwitchResult X r u v h K T p s := by
  obtain ⟨b,hk,ht,hi,hb,hh,hf⟩ := hc
  have hw := hb.track (w := switchRun X r u h K) hi (fun _ _ => rfl)
  obtain ⟨hp,hr⟩ := hh.sound (w := switchRun X r u h K) ha (fun i h => hw i (h.trans ht))
  exact ⟨hp,hr,hf.sound ha (hw _ le_rfl) (fun i hi' => restored_step X r u h (hk.trans hi'))⟩

theorem TailWitness.sound [CompleteSpace E] (hc : TailWitness X r u v h J N)
    (ha : Axes u v) (hk : J ≤ K) :
    RankedLimit (update X r u) u v true (switchRun X r u h K) := by
  obtain ⟨b,a,hi,hb,hx,hr,⟨y,e,q,B,he⟩,ha',hf⟩ := hc
  let w := switchRun X r u h K
  have hg (i : ℕ) (h : i < K) : w (i+1) = update X r 0 (w i) := by
    unfold w
    rw [switchRun,switchGate,ite_eq_left h]
  have hJ := hb.track (w := w) hi (fun i h => hg i (h.trans_le hk)) J le_rfl
  rw [hx] at hJ
  have hK : ∀ i, J ≤ i → i ≤ K → w i ∈ closedBall (a.center 0) (a.rad 0) := by
    intro i hj
    induction i, hj using Nat.le_induction with
    | base => exact fun _ => closedBall_subset_closedBall hr hJ
    | succ i hj ih =>
      intro hl
      rw [hg i hl]
      exact he.trap.inv (ih (by omega))
  have hs (i : ℕ) : w (i+K+1) = update X r u (w (i+K)) :=
    restored_step X r u h (by omega)
  have hm := ha'.track (w := fun i => w (i+K)) (by simp only [zero_add]; exact hK K hk le_rfl)
    (fun i _ => by rw [Nat.add_right_comm]; exact hs i)
  obtain ⟨z,hz,hr',ht,hl⟩ := hf.sound (w := fun i => w (i+K)) ha (hm N le_rfl)
    (fun i _ => by rw [Nat.add_right_comm]; exact hs i)
  exact ⟨z,hz,hr',(tendsto_add_atTop_iff_nat K).mp ht,hl⟩
end
end GaussianComparison.Attention.Shortcut
