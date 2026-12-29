import GaussianComparison.Limit.EdgeUniform
import GaussianComparison.Limit.ReplicaWeak
import GaussianComparison.Limit.ReplicaEndpoint
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
namespace Replica
open HierCode

theorem original_pair_gaussian {α γ β : ℝ} {n p : ℕ → ℕ} (T : Test)
    (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < β)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hs : Sizes α n p) :
    Tendsto (fun j => orig0 γ β (n j) (p j) fun _ _ i k => if i = k then 1 else 0)
      atTop (𝓝 (1 - kstar α γ/β)) ∧
    Tendsto (fun j => joint T γ β (n j) (p j) /
      (1 - orig0 γ β (n j) (p j) fun _ _ i k => if i = k then 1 else 0))
      atTop (𝓝 (target T.F (A0star α γ) (B0star α γ))) := by
  obtain ⟨hg,hi⟩ := Edge.gaussian_inputs hα hs
  exact original_pair T hα hγ hb hbelow hs hg hi

theorem original_weak_gaussian {α γ β : ℝ} {n p : ℕ → ℕ}
    (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < β)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hs : Sizes α n p) :
    Tendsto (fun j => conditionalLaw γ β (n j) (p j)) atTop
      (𝓝 (twoAtoms (A0star α γ) (B0star α γ))) := by
  obtain ⟨hg,hi⟩ := Edge.gaussian_inputs hα hs
  exact original_weak hα hγ hb hbelow hs hg hi

theorem iterated_endpoint_gaussian {α γ τ2 : ℝ} {n p : ℕ → ℕ}
    (hα : 1 < α) (hγ : 0 < γ) (ht : 0 < τ2)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hs : Sizes α n p) :
    let A := A0star α γ
    let B := B0star α γ
    let k := kstar α γ
    ∃ P R : ℝ → ℝ,
      (∀ β > k, Tendsto (fun j => orig0 γ β (n j) (p j) fun _ _ i l =>
        if i = l then 1 else 0) atTop (𝓝 (P β)) ∧
        Tendsto (fun j => β * remainder γ k β A B τ2 (n j) (p j)) atTop (𝓝 (R β))) ∧
      Tendsto P (𝓝[>] k) (𝓝 0) ∧ Tendsto R (𝓝[>] k) (𝓝 (2*k*A*B)) := by
  obtain ⟨hg,hi⟩ := Edge.gaussian_inputs hα hs
  exact iterated_endpoint hα hγ ht hbelow hs hg hi

end Replica
open Matrix FiniteRank

theorem prop_rootcond_b_gaussian {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ))) :
    let m := 1 - cs α (sq α γ)
    ∀ ε > 0, ∃ ε' > 0, ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X |
      ∀ e₁ : Mat (p j) 1, sqn e₁ = 1 → Wprime α X * e₁ =
          (sInf (Set.range (isHermitian_conjTranspose_mul_self (α ^ (-(1 / 2 : ℝ)) • X)).eigenvalues)) • e₁ →
        (unitUnif (p j)).real {u | |quadF (Wprime α X) u - sq α γ| ≤ ε' ∧ ε < |frob u e₁ ^ 2 - m|} ≤
          ε * (unitUnif (p j)).real {u | |quadF (Wprime α X) u - sq α γ| ≤ ε'}} := by
  obtain ⟨hg,hi⟩ := Edge.gaussian_inputs hα hs
  exact prop_rootcond_b hα hγ hs hbelow hg hi

end GaussianComparison.Limit
