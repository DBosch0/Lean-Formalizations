import GaussianComparison.Quant.PilotBins
import GaussianComparison.Quant.PilotLimit

namespace GaussianComparison.Quant.HaarPilot
open Filter Topology MeasureTheory Finset Equiv Sampling HaarMenu
open scoped BigOperators
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J] {D : Type*} [MeasurableSpace D]
    {M : Type*} [Fintype M] [DecidableEq M]

def trial (s : Finset M) (w : M → ℝ) (X : J → M → D → ℝ) (π : Perm M)
    (j : J) (ω : D) := loss s w (fun i => X j i ω) π

def excess (u : Finset M) (w : M → ℝ) (X : J → M → D → ℝ) (pick : Perm M → J)
    (ω : D) := 𝔼 π, (trial u w X π (pick π) ω - best (trial u w X π) ω)

omit [Fintype J] [Nonempty J] [Fintype M] [DecidableEq M] in
theorem trial_int {μ : Measure D} (s : Finset M) (w : M → ℝ) (X : J → M → D → ℝ)
    (hi : ∀ j i, Integrable (X j i) μ) (π : Perm M) (j : J) :
    Integrable (trial s w X π j) μ := by
  exact ((integrable_finsetSum s fun i _ =>
    (hi j (π i)).const_mul (w (π i))).div_const _).div_const _

theorem excess_int {μ : Measure D} (u : Finset M) (w : M → ℝ) (X : J → M → D → ℝ)
    (hi : ∀ j i, Integrable (X j i) μ) (pick : Perm M → J) :
    Integrable (excess u w X pick) μ := by
  unfold excess
  simp only [Finset.expect,NNRat.smul_def]
  have ht := trial_int u w X hi
  exact (integrable_finsetSum _ fun π _ => (ht π (pick π)).sub
    (extreme _ (ht π) _ univ_nonempty).2).const_mul _

omit [MeasurableSpace D] in
theorem positive (u : Finset M) (w : M → ℝ) (X : J → M → D → ℝ)
    (pick : Perm M → J) (ω : D) : 0 ≤ excess u w X pick ω :=
  expect_nonneg fun π _ => sub_nonneg.mpr (inf'_le _ (mem_univ (pick π)))

omit [MeasurableSpace D] in
theorem bound (hN : 1 < Fintype.card M) (s u : Finset M) (hs : s.Nonempty)
    (hu : u.Nonempty) {w : M → ℝ} (hw : ∀ i, 0 < w i) (hm : ∑ i, w i = Fintype.card M)
    {X : J → M → D → ℝ} {B : ℝ} (hB : 0 < B)
    (hx : ∀ j i ω, X j i ω ∈ Set.Icc (0:ℝ) B)
    (score : Perm M → J → ℝ) (pick : Perm M → J) (hp : ∀ π j, score π (pick π) ≤ score π j)
    (ω : D) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    excess u w X pick ω ≤ 2*(𝔼 π, largest (score π) (trial s w X π) ω) + 4*B*t/(1-t) +
      B*((Fintype.card J + 1 : ℝ)*(2*(energy w / (↑(min s.card u.card):ℝ)))/t^2) := by
  choose f _ hf using fun π => exists_mem_eq_inf' univ_nonempty (fun j => trial u w X π j ω)
  have he (π) : best (trial u w X π) ω = trial u w X π (f π) ω := hf π
  simp only [excess,he]
  exact PilotLimit.expected hN s u hs hu hw hm hB (fun j i => hx j i ω) score pick f (fun π => largest (score π) (trial s w X π) ω)
    (fun π j => by rw [abs_sub_comm]; exact le_sup' (fun k => |trial s w X π k ω-score π k|) (mem_univ j)) hp ht ht1


theorem pilot {I Ω : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    [∀ n, MeasurableSpace (Ω n)] (ν : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)] (hN : ∀ n, 1 < Fintype.card (I n))
    (s u : ∀ n, Finset (I n)) (hs : ∀ n, (s n).Nonempty) (hu : ∀ n, (u n).Nonempty)
    (w : ∀ n, I n → ℝ) (hw : ∀ n i, 0 < w n i) (hm : ∀ n, ∑ i, w n i = Fintype.card (I n))
    (X : ∀ n, J → I n → Ω n → ℝ) (hi : ∀ n j i, Integrable (X n j i) (ν n))
    {B : ℝ} (hB : 0 < B) (hx : ∀ n j i ω, X n j i ω ∈ Set.Icc (0:ℝ) B)
    (score : ∀ n, Perm (I n) → J → ℝ) (pick : ∀ n, Perm (I n) → J)
    (hp : ∀ n π j, score n π (pick n π) ≤ score n π j)
    (hr : Tendsto (fun n => energy (w n) / (↑(min (s n).card (u n).card):ℝ)) atTop (𝓝 0))
    (groups : ∀ (π : ∀ n, Perm (I n)) (j : J), Groups ν
      (fun n => score n (π n) j) (fun n => trial (s n) (w n) (X n) (π n) j))
    (bins : ∀ π j, PilotBins.Binned (groups π j)) :
    Tendsto (fun n => ∫ ω, excess (u n) (w n) (X n) (pick n) ω ∂ν n) atTop (𝓝 0) := by
  refine PilotLimit.limit ν (B:=B) (Fintype.card J) _ hr
    (fun n π => largest (score n π) (trial (s n) (w n) (X n) π))
    (fun n => excess (u n) (w n) (X n) (pick n))
    (fun n π => errors _ _ (trial_int _ _ _ (hi n) π))
    (fun n => excess_int _ _ _ (hi n) _) (fun n => positive _ _ _ _) ?_
    (fun n ω _ ht ht1 => bound (hN n) _ _ (hs n) (hu n) (hw n) (hm n) hB (hx n)
      (score n) (pick n) (hp n) ω ht ht1)
  intro π
  exact (HaarMenu.pool (groups π) (fun j => PilotBins.tight _ (bins π j))
    (fun n => pick n (π n)) (fun n => hp n (π n))).1
end
end GaussianComparison.Quant.HaarPilot
