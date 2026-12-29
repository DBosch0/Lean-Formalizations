/-
Paper IV, `app:lbk`, Step 4: the comparison on an exact inner shell, uniformly over the landscapes with a common modulus, and
Gaussian concentration for Lipschitz functions.

**Status: proved** (from `lem_offshell_u`).
-/
import GaussianComparison.Attention.KLinAlg
import GaussianComparison.Gaussian.Conc

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped MatrixOrder

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Static GaussianComparison.Gauss

namespace KLin

/-- Gaussian concentration on `gaussV 1`. -/
lemma lip_conc {ι : Type} [Fintype ι] {F : (ι → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * √(∑ i : ι, (x i - y i) ^ 2)) {t : ℝ} (ht : 0 ≤ t) :
    (gaussV (E := ι) 1).real {x | t ≤ |F x - ∫ y, F y ∂(gaussV 1)|} ≤ 2 * exp (-t ^ 2 / (2 * K ^ 2)) := by
  classical
  set φ : EuclideanSpace ℝ ι → ℝ := fun x => F (WithLp.ofLp x)
  have hφ : GaussianComparison.Bridge.IsLip φ K := fun a b => by
    refine (hF _ _).trans (le_of_eq ?_)
    rw [EuclideanSpace.norm_eq]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hc : Continuous (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := (EuclideanSpace.equiv ι ℝ).symm.continuous
  have hmap : (gaussV (E := ι) 1).map (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) = stdGaussian (EuclideanSpace ℝ ι) := map_pi_eq_stdGaussian
  have hφc : Continuous φ := hφ.cont hK
  have hmean : ∫ y, F y ∂(gaussV 1) = ∫ y, φ y ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [← hmap, integral_map hc.measurable.aemeasurable hφc.aestronglyMeasurable]
  obtain ⟨h1, h2⟩ := gaussian_conc_tail_std hK hφ ht
  rw [← hmean, ← hmap] at h1 h2
  set m := ∫ y, F y ∂(gaussV 1)
  have m1 : MeasurableSet {x : EuclideanSpace ℝ ι | t ≤ φ x - m} := measurableSet_le measurable_const (hφc.measurable.sub_const _)
  have m2 : MeasurableSet {x : EuclideanSpace ℝ ι | φ x - m ≤ -t} := measurableSet_le (hφc.measurable.sub_const _) measurable_const
  rw [map_measureReal_apply hc.measurable m1] at h1
  rw [map_measureReal_apply hc.measurable m2] at h2
  have hsub : {x | t ≤ |F x - m|} ⊆ (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹' {x | t ≤ φ x - m} ∪ (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹' {x | φ x - m ≤ -t} := fun x hx => by
    rcases le_abs.1 (show t ≤ |F x - m| from hx) with h | h
    · exact Or.inl h
    · exact Or.inr (by show F x - m ≤ -t; linarith)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  linarith

variable {k : ℕ}

/-- The exact shell `YᵀY = NΞ`. -/
def Sh (N : ℕ) (Ξ : Matrix (Fin k) (Fin k) ℝ) : Set (Mat N k) := {Y | OnShell (N : ℝ) Ξ Y}

lemma Sh_nonempty {N : ℕ} (h : k ≤ N) {Ξ : Matrix (Fin k) (Fin k) ℝ} (hΞ : Ξ.PosSemidef) : (Sh N Ξ).Nonempty := by
  refine ⟨√(N : ℝ) • (V0 N k * CFC.sqrt Ξ), ?_⟩
  show _ * _ = _
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (Nat.cast_nonneg _), transpose_mul, sqrtT,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (V0 N k), V0_gram h, Matrix.one_mul, sq_sqrt' hΞ]

lemma Sh_frob {N : ℕ} {Ξ : Matrix (Fin k) (Fin k) ℝ} {Y : Mat N k} (hY : Y ∈ Sh N Ξ) : frob Y Y = N * trace Ξ := by
  rw [frob_eq_trace, show Yᵀ * Y = _ from hY, trace_smul, smul_eq_mul]

/-- Closed sets of matrices with bounded entries are compact. -/
lemma compact_mat {a b : ℕ} {S : Set (Matrix (Fin a) (Fin b) ℝ)} (hS : IsClosed S) {B : ℝ} (hB : ∀ A ∈ S, ∀ i j, |A i j| ≤ B) : IsCompact S := by
  have h : IsCompact (Set.univ.pi fun _ : Fin a => Set.univ.pi fun _ : Fin b => Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  exact h.of_isClosed_subset hS fun A hA i _ j _ => abs_le.1 (hB A hA i j)

lemma entry_sq_le_frob {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) (j : Fin b) : A i j ^ 2 ≤ frob A A := by
  rw [pow_two]
  exact (Finset.single_le_sum (f := fun j => A i j * A i j) (fun _ _ => mul_self_nonneg _) (mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, A i j * A i j) (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (mem_univ i))

lemma Sh_compact (N : ℕ) (Ξ : Matrix (Fin k) (Fin k) ℝ) : IsCompact (X := Matrix (Fin N) (Fin k) ℝ) (Sh N Ξ) := by
  refine compact_mat (S := Sh N Ξ) (B := √(N * trace Ξ)) ?_ fun Y hY i j => ?_
  · exact isClosed_eq (f := fun Y : Matrix (Fin N) (Fin k) ℝ => Yᵀ * Y) (by fun_prop) continuous_const
  · exact Real.abs_le_sqrt ((entry_sq_le_frob Y i j).trans (Sh_frob hY).le)

lemma cg_Sh {N : ℕ} (hN : 0 < N) {Ξ : Matrix (Fin k) (Fin k) ℝ} {Y : Mat N k} (hY : Y ∈ Sh N Ξ) : cg (N : ℝ) Y Y = Ξ := by
  unfold cg
  rw [show Yᵀ * Y = _ from hY, smul_smul, inv_mul_cancel₀ (Nat.cast_pos.2 hN).ne', one_smul]

/-- `E V_aux` on the exact shell. -/
def EVs {N p m : ℕ} (Ξ : Matrix (Fin k) (Fin k) ℝ) (SRu : Set (Mat p k × (Fin m → ℝ))) (f : Mat N k → Mat p k × (Fin m → ℝ) → ℝ) : ℝ :=
  ∫ ω, mmSet (Sh N Ξ) SRu (fun L Ru => PsiGor L Ru.1 ω + f L Ru) ∂(gaussV 1)

/-- The linear modulus. -/
def linM (K : ℝ) (t : ℝ) : ℝ := K * max t 0

lemma linM_modulus {K : ℝ} (hK : 0 ≤ K) : Modulus (linM K) where
  mono := fun a b h => mul_le_mul_of_nonneg_left (max_le_max_right _ h) hK
  nonneg := fun x => mul_nonneg hK (le_max_right _ _)
  tendsto := by
    have : Continuous (linM K) := by unfold linM; fun_prop
    have h := this.tendsto 0
    simp only [linM, max_self, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds

/-- **The comparison on an exact inner shell**, uniform over landscapes with modulus `K d`. -/
theorem shell_uniform {α : ℝ} (hα : 0 < α) {N p m : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hp : ∀ᶠ j in atTop, 0 < p j)
    (hNp : Tendsto (fun j => (N j : ℝ) / p j) atTop (𝓝 α)) {Ξ : Matrix (Fin k) (Fin k) ℝ} (hΞ : Ξ.PosDef)
    {KR : Set (Matrix (Fin k) (Fin k) ℝ)} (hKR : IsCompact KR) (hKRpd : ∀ Q ∈ KR, Q.PosDef)
    {SRu : ∀ j, Set (Mat (p j) k × (Fin (m j) → ℝ))} (hcR : ∀ᶠ j in atTop, IsCompact (X := Matrix (Fin (p j)) (Fin k) ℝ × (Fin (m j) → ℝ)) (SRu j))
    (hR0 : ∀ᶠ j in atTop, (SRu j).Nonempty) (hGR : ∀ j, ∀ Ru ∈ SRu j, cg (p j : ℝ) Ru.1 Ru.1 ∈ KR)
    {Cm : ℝ} (hm : ∀ j, (m j : ℝ) ≤ Cm * N j) (hu : ∀ j, ∀ Ru ∈ SRu j, √(∑ i, Ru.2 i ^ 2) ≤ Cm * √(N j : ℝ))
    {K : ℝ} (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ f : Mat (N j) k → Mat (p j) k × (Fin (m j) → ℝ) → ℝ, ModContU (linM K) (Sh (N j) Ξ) (SRu j) f →
      EVs Ξ (SRu j) f - ε * N j ≤ EV1u (Sh (N j) Ξ) (SRu j) f := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hev := hp.and (hR0.and ((hN.eventually_ge_atTop k).and ((hN.eventually_gt_atTop 0).and hcR)))
  obtain ⟨φ, hφ, hprop⟩ := Filter.extraction_of_frequently_atTop (hnot.and_eventually hev)
  have h1 : ∀ r, ∃ f : Mat (N (φ r)) k → Mat (p (φ r)) k × (Fin (m (φ r)) → ℝ) → ℝ, ModContU (linM K) (Sh (N (φ r)) Ξ) (SRu (φ r)) f ∧
      EV1u (Sh (N (φ r)) Ξ) (SRu (φ r)) f < EVs Ξ (SRu (φ r)) f - ε * N (φ r) := fun r => by
    have := (hprop r).1; push Not at this; exact this
  choose f hf hfb using h1
  have hφt := hφ.tendsto_atTop
  have hN0 : ∀ r, 0 < N (φ r) := fun r => (hprop r).2.2.2.2.1
  obtain ⟨C, hC, hmain⟩ := lem_offshell_u hα (n := fun r => N (φ r)) (p := fun r => p (φ r)) (m := fun r => m (φ r))
    (fun r => ⟨hN0 r, (hprop r).2.1⟩) (hN.comp hφt) (hNp.comp hφt) (KL := {Ξ}) isCompact_singleton hKR
    (fun Q hQ => by rw [Set.mem_singleton_iff.1 hQ]; exact hΞ) hKRpd (SL := fun r => Sh (N (φ r)) Ξ) (fun r => Sh_compact _ _) (fun r => (hprop r).2.2.2.2.2)
    (fun r => Sh_nonempty (hprop r).2.2.2.1 hΞ.posSemidef) (fun r => (hprop r).2.2.1) (fun r L hL => cg_Sh (hN0 r) hL) (fun r => hGR _)
    (fun r => hm _) (fun r => hu _) (linM_modulus hK) hf
  set δ := ε / 2 / (C * (1 + K * C))
  have hδ : 0 < δ := by positivity
  obtain ⟨r, hr⟩ := (hmain δ hδ (ε / 2) (by positivity)).exists
  have hsl : sliceL (Sh (N (φ r)) Ξ) Ξ δ = Sh (N (φ r)) Ξ := by
    ext L
    refine ⟨fun h => h.1, fun h => ⟨h, fun w => ?_⟩⟩
    rw [cg_Sh (hN0 r) h, sub_self, zero_mulVec, dotProduct_zero, abs_zero]
    exact mul_nonneg hδ.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have h2 := hr Ξ rfl (by rw [hsl]; exact Sh_nonempty (hprop r).2.2.2.1 hΞ.posSemidef)
  have h3 : EVauxu (Sh (N (φ r)) Ξ) (SRu (φ r)) (f r) Ξ δ = EVs Ξ (SRu (φ r)) (f r) := by unfold EVauxu EVs; rw [hsl]
  have hNr : (0 : ℝ) < N (φ r) := Nat.cast_pos.2 (hN0 r)
  rw [h3, le_div_iff₀ hNr] at h2
  have h4 : C * (δ + linM K (C * δ)) = ε / 2 := by
    unfold linM
    rw [max_eq_left (by positivity)]
    simp only [δ]; field_simp
  rw [h4] at h2
  have := hfb r
  linarith

end KLin

end GaussianComparison.Attention
