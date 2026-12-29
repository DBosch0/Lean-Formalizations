/- Distinct blocks, conditional on code and root. The remaining rate
estimates concern only unnormalised Gaussian moments and the free energy. -/
import GaussianComparison.Limit.ReplicaOuter
open MeasureTheory Real Filter Topology Set Finset
noncomputable section
namespace GaussianComparison.Limit.Replica.Outer

def bad (ε x : ℝ) : ℝ := if ε < |x| then 1 else 0

def pairBad {I : Type} [DecidableEq I] (ε r : ℝ) (v : I → ℝ) (x : I → I → ℝ) (i j : I) :=
  if i = j then 0 else bad (3*ε) (v i * v j + x i j - r^2)

def transverse {I : Type} [DecidableEq I] (ε : ℝ) (x : I → I → ℝ) (i j : I) :=
  if i = j then 0 else bad ε (x i j)

private theorem bad_unit (ε x : ℝ) : bad ε x ∈ Icc (0:ℝ) 1 := by
  unfold bad; split <;> simp

private theorem pair_control {I : Type} [DecidableEq I] {ε r : ℝ} {v : I → ℝ}
    (hr : |r| ≤ 1) (hv : ∀ i, |v i| ≤ 1) (x : I → I → ℝ) (i j : I) :
    pairBad ε r v x i j ≤ 0 + bad ε (v i-r) + bad ε (v j-r) + transverse ε x i j := by
  have hi := (bad_unit ε (v i-r)).1
  have hj := (bad_unit ε (v j-r)).1
  have hx := (bad_unit ε (x i j)).1
  unfold pairBad transverse
  split
  · positivity
  have hu := (bad_unit (3*ε) (v i*v j+x i j-r^2)).2
  by_cases h : ε < |v i-r|
  · rw [show bad ε (v i-r) = 1 from ite_eq_left h]; linarith
  by_cases h' : ε < |v j-r|
  · rw [show bad ε (v j-r) = 1 from ite_eq_left h']; linarith
  by_cases h'' : ε < |x i j|
  · rw [show bad ε (x i j) = 1 from ite_eq_left h'']; linarith
  have ha := root_overlap (hv j) hr (le_of_not_gt h) (le_of_not_gt h') (le_of_not_gt h'')
  rw [show bad (3*ε) (v i*v j+x i j-r^2) = 0 from ite_eq_right ha.not_gt]
  positivity

def envelope {I : Type} {p : ℕ} (b : I → ℝ) (a : I → Fin p → ℝ) (κ R : ℝ) (i : I) :=
  exp (κ*b i + κ^2*(a i ⬝ᵥ a i)/2 - R)

theorem outer_limit {I : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Nonempty (I j)] {p : ℕ → ℕ} (b : ∀ j, I j → ℝ) (a : ∀ j, I j → Fin (p j) → ℝ)
    (v : ∀ j, I j → ℝ) (x : ∀ j, I j → I j → ℝ)
    {β κ r ε : ℝ} (hk : κ < β) (hk0 : 0 < κ) (hr : |r| ≤ 1) (hv : ∀ j i, |v j i| ≤ 1)
    (R δ : ℕ → ℝ) (hd : Tendsto δ atTop atTop)
    (hN : ∀ j, exp (R j) ≤ N (b j) (a j) β κ)
    (hnear : ∀ j i, |v j i-r| ≤ ε →
      κ*b j i + κ^2*(a j i ⬝ᵥ a j i)/2 ≤ R j - δ j)
    (hfar : Tendsto (fun j => ∑ i, envelope (b j) (a j) κ (R j) i * bad ε (v j i-r))
      atTop (𝓝 0))
    (hcross : Tendsto (fun j => ∑ i, ∑ k, envelope (b j) (a j) κ (R j) i *
      envelope (b j) (a j) κ (R j) k * transverse ε (x j) i k) atTop (𝓝 0)) :
    let w := fun j => indexProb (b j) (a j) β κ
    Tendsto (fun j => (∑ i, w j i * w j i) +
      ∑ i, ∑ k, w j i * w j k * pairBad ε r (v j) (x j) i k) atTop (𝓝 0) := by
  intro w
  have hw (j) := probabilities (b j) (a j) hk (hk0.trans hk)
  have hu (j i) : w j i ≤ envelope (b j) (a j) κ (R j) i := by
    refine ((hw j).2.2 i).trans ?_
    unfold majorant envelope
    rw [exp_sub]
    exact div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) (hN j)
  exact auxiliary_limit w (fun j => envelope (b j) (a j) κ (R j))
    (fun j i => bad ε (v j i-r)) (fun j => transverse ε (x j))
    (t := fun j => exp (-δ j)) (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hd))
    (tendsto_const_nhds (x := (0:ℝ))) (fun j => (hw j).1) (fun j => (hw j).2.1)
    hu (fun _ _ => (bad_unit ..).1) (by intro j i k; unfold transverse; split; exact le_rfl; exact (bad_unit ..).1)
    (by
      intro j i
      by_cases h : ε < |v j i-r|
      · rw [show bad ε (v j i-r) = 1 from ite_eq_left h]
        exact ((single_le_sum (f := w j) (fun k _ => (hw j).1 k) (mem_univ i)).trans
          (hw j).2.1.le).trans (le_add_of_nonneg_left (exp_pos _).le)
      refine (hu j i).trans (le_add_of_le_of_nonneg ?_ (bad_unit ..).1)
      unfold envelope
      rw [exp_le_exp]
      linarith [hnear j i (le_of_not_gt h)])
    hfar hcross (fun j => pairBad ε r (v j) (x j))
    (by intro j i k; unfold pairBad; split; exact le_rfl; exact (bad_unit ..).1)
    (fun j => pair_control hr (hv j) (x j))
end GaussianComparison.Limit.Replica.Outer
