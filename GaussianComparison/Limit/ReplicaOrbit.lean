/- The common fair sign for two overlaps. A single orbit average controls
every Lipschitz observable of the pair, including at zero coordinates. -/
import GaussianComparison.Limit.ReplicaAverage
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
variable {p : ℕ}

def phase (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

def target (F : ℝ → ℝ → ℝ) (A B : ℝ) := (F A B + F (-A) (-B))/2

def orbit (u : Fin p → ℝ) (F : ℝ → ℝ → ℝ) (a b : Fin p → ℝ) :=
  (∑ σ : Fin p → Bool, F (∑ k, spin σ k * (u k * a k)) (∑ k, spin σ k * (u k * b k))) /
    Fintype.card (Fin p → Bool)

private theorem fair (o : Fin p) (u : Fin p → ℝ) (hu : ∀ i, u i ^ 2 = 1)
    (F : ℝ → ℝ → ℝ) (A B : ℝ) :
    (∑ σ : Fin p → Bool, F (spin σ o * (u o * A)) (spin σ o * (u o * B))) =
    (Fintype.card (Fin p → Bool):ℝ) * target F A B := by
  let f := fun σ : Fin p → Bool => Function.update σ o (!σ o)
  have hf : Function.Involutive f := by
    intro σ; ext k; by_cases h : k = o <;> simp [f,h]
  let e : Equiv.Perm (Fin p → Bool) := ⟨f,f,hf,hf⟩
  let g := fun σ => F (spin σ o * (u o * A)) (spin σ o * (u o * B))
  have hg (σ) : g σ + g (e σ) = F A B + F (-A) (-B) := by
    change g σ + g (f σ) = _
    rcases sq_eq_one_iff.mp (hu o) with h|h <;> cases hs : σ o <;>
      simp [g,f,spin,h,hs,add_comm]
  have h : ∑ σ, (g σ + g (e σ)) = (Fintype.card (Fin p → Bool):ℝ) * (F A B + F (-A) (-B)) := by
    simp [hg]; ring
  rw [sum_add_distrib,Equiv.sum_comp] at h
  change ∑ σ, g σ = _
  unfold target; linarith

def amp (a b : Fin p → ℝ) (i : Fin p) := √(a i) * √(b i)

private theorem errors (o : Fin p) (u : Fin p → ℝ) (hu : ∀ i, u i ^ 2 = 1)
    (A : ℝ) (a b : Fin p → ℝ) :
    (∑ σ : Fin p → Bool, ((∑ k, spin σ k * (u k * amp a b k)) - spin σ o * (u o * A))^2) /
      Fintype.card (Fin p → Bool) = mse o A a b := by
  have he (σ) : (∑ k, spin σ k * (u k * amp a b k)) - spin σ o * (u o * A) =
      ∑ k, spin σ k * (u k * coeff o A a b k) := by
    simp [coeff,amp,mul_sub,sum_sub_distrib,mul_ite]
  simp_rw [he]
  unfold mse
  rw [spin_sq,spin_sq]
  simp only [mul_pow,hu,one_mul]

set_option maxHeartbeats 600000 in
theorem orbit_test (o : Fin p) (u : Fin p → ℝ) (hu : ∀ i, u i ^ 2 = 1)
    (F : ℝ → ℝ → ℝ) (hf : ∀ x y z w, |F x y - F z w| ≤ |x-z| + |y-w|)
    (A B : ℝ) (a b c d : Fin p → ℝ) {ε : ℝ} (he : 0 < ε) :
    |orbit u F (amp a b) (amp c d) - target F A B| ≤
      ε + (mse o A a b + mse o B c d) / ε := by
  let N := (Fintype.card (Fin p → Bool):ℝ)
  have hn : 0 < N := by unfold N; positivity
  let x := fun σ => ∑ k, spin σ k * (u k * amp a b k)
  let y := fun σ => ∑ k, spin σ k * (u k * amp c d k)
  let z := fun σ => spin σ o * (u o * A)
  let w := fun σ => spin σ o * (u o * B)
  have h (σ) : |F (x σ) (y σ) - F (z σ) (w σ)| ≤
      ε + ((x σ-z σ)^2+(y σ-w σ)^2)/ε := by
    refine (hf ..).trans ?_
    rw [← sub_le_iff_le_add',le_div_iff₀ he]
    nlinarith [sq_nonneg (|x σ-z σ|-ε/2),sq_nonneg (|y σ-w σ|-ε/2),
      sq_abs (x σ-z σ),sq_abs (y σ-w σ)]
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun σ _ => h σ))
  rw [sum_sub_distrib,sum_add_distrib,← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have ht : (∑ σ, F (z σ) (w σ)) = N * target F A B := fair o u hu F A B
  rw [ht] at hs
  rw [← errors o u hu A,← errors o u hu B]
  change |(∑ σ, F (x σ) (y σ))/N - _| ≤ ε +
    (((∑ σ, (x σ-z σ)^2)/N) + ((∑ σ, (y σ-w σ)^2)/N))/ε
  rw [div_sub' hn.ne',abs_div,abs_of_pos hn,div_le_iff₀ hn]
  exact hs.trans_eq (by unfold N; field_simp)
end GaussianComparison.Limit.Replica
