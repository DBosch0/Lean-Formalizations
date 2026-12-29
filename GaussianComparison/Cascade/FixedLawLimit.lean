import GaussianComparison.Cascade.FixedLaw
import GaussianComparison.Cascade.WeightedGap

/-! Passing from finite approximations to a fixed-law chord. Optimisation is
performed before passing to the limit. Neither the field corrections nor the
Hessians need to converge with the size of the approximation. -/
open Finset Filter Topology Submodule
open scoped InnerProductSpace
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw
variable {m k : ℕ}

/-- Second difference of a negative pressure along a joint covariance and
field variation. The term ν·f has zero second difference. -/
def second (P : ℝ → Field m → ℝ) (t : ℝ) (f z : Field m) (d : ℝ) :=
  (P (t-d) (f - d • z) + P (t+d) (f + d • z) - 2 * P t f) / d^2

/-- A sufficient differential test at one field. The space C consists of
constant corrections. The Hessian identity needs to be checked after
averaging a correction over leaf permutations, hence the upper bound on W. -/
def SecondTest (P : ℝ → Field m → ℝ) (t : ℝ) (f : Field m) : Prop :=
  ∃ (z : Field m) (h : ℝ), 0 ≤ h ∧ Tendsto (second P t f z) (𝓝[>] 0) (𝓝 h)

theorem secondTest_of_operator {E T J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [AddCommGroup T] [Module ℝ T] [Fintype J]
    (P : ℝ → Field m → ℝ) (t : ℝ) (f : Field m)
    (C : Submodule ℝ E) (s : Finset J) (L : T →ₗ[ℝ] E) (D : J → T → T)
    (embed : T → E) (DL : J → T → E) (R : T → ℝ)
    (green : ∀ u, ⟪L u, embed u⟫_ℝ = -∑ j, ‖embed (D j u)‖ ^ 2)
    (greenL : ∀ u, ‖L u‖ ^ 2 = -∑ j, ⟪DL j u, embed (D j u)⟫_ℝ)
    (comm : ∀ u, ∑ j, ⟪L (D j u) - DL j u, embed (D j u)⟫_ℝ = R u)
    (curv : ∀ u, ∑ j ∈ s, ‖embed (D j u)‖ ^ 2 ≤ R u)
    (kernel : ∀ v : E, (∀ u, ⟪L u, v⟫_ℝ = 0) → v ∈ C)
    (v : E) (dv : J → E)
    (parts : ∀ u, ⟪v, L u⟫_ℝ = -∑ j ∈ s, ⟪dv j, embed (D j u)⟫_ℝ)
    (hess : ∀ c ∈ C, ∃ (z : Field m) (W : ℝ), W ≤ ‖v+c‖^2 ∧
      Tendsto (second P t f z) (𝓝[>] 0) (𝓝 ((∑ j ∈ s, ‖dv j‖^2) - W))) :
    SecondTest P t f := by
  obtain ⟨c,hc,hle⟩ := weighted_gap C s L (fun j u => embed (D j u)) kernel
    (coercive s L D embed DL R green greenL comm curv) v dv parts
  obtain ⟨z,W,hW,ht⟩ := hess c hc
  exact ⟨z,_,sub_nonneg.mpr (hW.trans hle),ht⟩

/-- The infimum over the field in the pressure convention is a supremum
for the negative pressure used in Paper V. -/
structure Approx (ν : Field m) where
  P : ℝ → Field m → ℝ
  value : ℝ → ℝ
  cont : ContinuousOn value (Set.Icc 0 1)
  upper : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f, P t f + ∑ i, ν i * f i ≤ value t
  attains : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ f, value t = P t f + ∑ i, ν i * f i

theorem Approx.chord {ν : Field m} (A : Approx ν)
    (htest : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ f, SecondTest A.P t f)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    A.value u ≤ (1-u)*A.value 0 + u*A.value 1 := by
  refine chord_of_second_difference _ A.cont ?_ u hu
  intro t ht e he
  obtain ⟨f,hf⟩ := A.attains t ht
  obtain ⟨z,h,hh,H⟩ := htest t ht f
  have ht1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)
  have ht2 : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < 1-t :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr ht.2))
  have ht0 : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,h1,h2,h3⟩ := (ht0.and (ht1.and (ht2.and
    (H.eventually (lt_mem_nhds (show -e < h by linarith)))))).exists
  unfold second at h3
  have l := A.upper (t-d) ⟨by linarith,by linarith [ht.2]⟩ (f - d • z)
  have r := A.upper (t+d) ⟨by linarith,by linarith⟩ (f + d • z)
  have h4 := (lt_div_iff₀ (sq_pos_of_pos hd)).mp h3
  simp only [Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib] at l r
  exact ⟨d,hd,h1.le,by linarith,by linarith⟩

theorem of_approximations {V : Fin m → Fin k → ℝ} {μ : Field m}
    (hV : FinSet V μ) (hU : UnitV V)
    (h : ∀ {r : ℕ} {a b : Grid k}, PDT r a → PDT r b → ∀ {ν}, IntType ν →
      ∃ A : ℕ → Approx ν, (∀ n, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ f, SecondTest (A n).P t f) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => (A n).value u) atTop
          (𝓝 (val V μ ν r (line a b u)))) : HypCtype V μ := by
  apply of_strict_grids hV hU
  intro r a b ha hb ν hν u hu
  obtain ⟨A,hA,hlim⟩ := h ha hb hν
  have h0 := hlim 0 (by simp)
  have h1 := hlim 1 (by simp)
  rw [show line a b 0 = a by simp [line]] at h0
  rw [show line a b 1 = b by simp [line]] at h1
  refine le_of_tendsto_of_tendsto (hlim u hu) ((h0.const_mul (1-u)).add (h1.const_mul u)) ?_
  exact Eventually.of_forall fun n => (A n).chord (hA n) u hu

end GaussianComparison.Cascade.FixedLaw
