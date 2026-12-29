import GaussianComparison.Static.SyncOrder

/-! Reconstruction on the ordered support and Panchenko synchronization.
A one-sided Lipschitz extension preserves monotonicity on the entire real line. -/
open MeasureTheory Finset
noncomputable section
namespace GaussianComparison.Static
namespace Sync

variable {r : ℕ}

private def total (x : Fin r → ℝ) := ∑ k, x k

private lemma reconstruct (S : Set (Fin r → ℝ)) (hne : S.Nonempty)
    (ord : ∀ x ∈ S, ∀ y ∈ S, ∀ j k, y j < x j → y k ≤ x k) (j : Fin r) :
    ∃ L : ℝ → ℝ, (Monotone L ∧ LipschitzWith 1 L) ∧ ∀ x ∈ S, x j = L (total x) := by
  let cone := fun (t : ℝ) (x : Fin r → ℝ) => x j - max 0 (total x - t)
  let L := fun t => sSup (cone t '' S)
  have bound : ∀ x ∈ S, ∀ y ∈ S, cone (total y) x ≤ y j := by
    intro x hx y hy
    unfold cone
    rcases le_or_gt (x j) (y j) with e|e
    · exact (sub_le_self _ (le_max_left _ _)).trans e
    have hh : x j - y j ≤ ∑ k, (x k - y k) :=
      single_le_sum (f := fun k => x k - y k) (fun k _ => sub_nonneg.mpr (ord x hx y hy j k e))
        (mem_univ j)
    rw [sum_sub_distrib] at hh
    change x j - y j ≤ total x - total y at hh
    linarith [le_max_right (0 : ℝ) (total x - total y)]
  have move : ∀ t u x, cone t x ≤ cone u x + max 0 (t-u) := by
    intro t u x
    unfold cone
    rcases le_total 0 (total x - u) with h|h
    · rw [max_eq_right h]
      linarith [le_max_right (0 : ℝ) (total x - t), le_max_right (0 : ℝ) (t-u)]
    · rw [max_eq_left h]
      linarith [le_max_left (0 : ℝ) (total x - t), le_max_left (0 : ℝ) (t-u)]
  have bdd : ∀ t, BddAbove (cone t '' S) := by
    intro t
    obtain ⟨y,hy⟩ := hne
    refine ⟨y j + max 0 (t - total y), ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (move _ _ _).trans (add_le_add_left (bound x hx y hy) _)
  have delta : ∀ t u, L t ≤ L u + max 0 (t-u) := by
    intro t u
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact (move _ _ _).trans (add_le_add_left (le_csSup (bdd u) ⟨x,hx,rfl⟩) _)
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · intro t u htu
    simpa [max_eq_left (sub_nonpos.mpr htu)] using delta t u
  · rw [lipschitzWith_iff_dist_le_mul]
    intro t u
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    have h1 := (delta t u).trans (add_le_add_right
      (max_le (abs_nonneg (t-u)) (le_abs_self (t-u))) _)
    have h2 := (delta u t).trans (add_le_add_right
      (max_le (abs_nonneg (u-t)) (le_abs_self (u-t))) _)
    rw [abs_sub_comm u t] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro y hy
    apply le_antisymm
    · have h : cone (total y) y ≤ L (total y) := le_csSup (bdd _) ⟨y,hy,rfl⟩
      simpa [cone] using h
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨x,hx,rfl⟩
      exact bound x hx y hy

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Λ : Fin r → ℕ → ℕ → Ω → ℝ}

private lemma swap_law (h : ScalarGG P Λ) (a b i l : ℕ) :
    P.map (vec Λ (Equiv.swap a b i) (Equiv.swap a b l)) = P.map (vec Λ i l) := by
  let F := fun (w : Fin r → ℕ → ℕ → ℝ) j => w j i l
  have hf : Measurable F := by unfold F; fun_prop
  have hm : ∀ σ : ℕ → ℕ, Measurable fun ω k i l => Λ k (σ i) (σ l) ω :=
    fun σ => Measurable.of_eval fun k => Measurable.of_eval fun i =>
      Measurable.of_eval fun l => h.meas _ _ _
  have e := congrArg (fun μ : Measure (Fin r → ℕ → ℕ → ℝ) => μ.map F) (h.exch a b)
  rw [Measure.map_map hf (hm (Equiv.swap a b)),
    Measure.map_map hf (show Measurable (fun ω k i l => Λ k i l ω) from hm id)] at e
  exact e

private lemma pair_law (h : ScalarGG P Λ) (i l : ℕ) (hil : i ≠ l) :
    P.map (vec Λ i l) = P.map (vec Λ 0 1) := by
  let u := Equiv.swap 0 i 1
  have hui : u ≠ i := by
    simpa [Equiv.swap_apply_left] using (Equiv.swap 0 i).injective.ne (one_ne_zero : (1 : ℕ) ≠ 0)
  calc
    _ = P.map (vec Λ i u) := by
      simpa [Equiv.swap_apply_of_ne_of_ne hui.symm hil] using swap_law h u l i u
    _ = _ := by simpa [u] using swap_law h 0 i 0 1

end Sync

open Sync in
/-- Panchenko synchronization for the joint scalar GG identities of Paper II.
No normalization of the individual diagonal constants is required. -/
theorem syncFact : SyncFact := by
  intro Ω _ P _ r Λ h
  let μ := P.map (vec Λ 0 1)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (mvec h 0 1).aemeasurable).2 inferInstance
  have hne := Measure.nonempty_support (μ := μ) (by exact NeZero.ne μ)
  choose L hL he using reconstruct μ.support hne
    (fun _ hx _ hy => ordered h hx hy)
  refine ⟨L,hL,fun j i l hil => ?_⟩
  have hs : ∀ᵐ x ∂P.map (vec Λ i l), x ∈ μ.support := by
    rw [pair_law h i l hil]
    exact Measure.support_mem_ae
  filter_upwards [ae_of_ae_map (mvec h _ _).aemeasurable hs] with ω hw
  exact he j _ hw

end GaussianComparison.Static
