/-
Paper IV, `app:lbk`: the lower bound near a point `(Θ₀, Q₀)`: with probability tending to one, every `(Θ, R)` with `Θ` near
`Θ₀` and `RᵀR` near `Q₀` has loss at least `n (e₀ − ε)`.

**Status: proved** (from the off-shell comparison).
-/
import GaussianComparison.Attention.KEvents

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped MatrixOrder

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Static GaussianComparison.Gauss Explore
open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

namespace KLin

lemma quad_le_trace {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosSemidef) (w : Fin k → ℝ) : w ⬝ᵥ (Q *ᵥ w) ≤ trace Q * (w ⬝ᵥ w) := by
  set s := CFC.sqrt Q
  have h1 : w ⬝ᵥ (Q *ᵥ w) = ∑ i, (s *ᵥ w) i ^ 2 := by
    rw [← sq_sqrt' hQ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sqrtT]
    simp only [dotProduct, ← pow_two]; rfl
  have h2 : trace Q = ∑ i, ∑ j, s i j ^ 2 := by
    have : frob s s = trace Q := by rw [frob_eq_trace, sqrtT, sq_sqrt' hQ]
    rw [← this]; simp only [frob, ← pow_two]
  rw [h1, h2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mulVec, dotProduct, ← pow_two]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma le_mmSet {E F : Type*} {Su : Set E} {Sv : Set F} {H : E → F → ℝ} {c Mb : ℝ} (hv : Sv.Nonempty) (hB : ∀ u ∈ Su, ∀ v ∈ Sv, |H u v| ≤ Mb)
    (h : ∀ v ∈ Sv, ∃ u ∈ Su, c ≤ H u v) : c ≤ mmSet Su Sv H := by
  refine le_csInf (hv.image _) ?_
  rintro _ ⟨v, hv', rfl⟩
  obtain ⟨u, hu, hc⟩ := h v hv'
  exact hc.trans (le_csSup ⟨Mb, by rintro _ ⟨u', hu', rfl⟩; exact (abs_le.1 (hB u' hu' v hv')).2⟩ ⟨u, hu, rfl⟩)

variable (M : GenModel)

/-- The two random values. -/
def F1 {n p : ℕ} (Ξ Q0 : Matrix (Fin M.k) (Fin M.k) ℝ) (Θ0 : Matrix (Fin M.s) (Fin M.k) ℝ) (ε δ Cu : ℝ) (z : Fin n → Fin M.L × Fin M.s → ℝ) (ω : Noise (n * M.L) p M.k → ℝ) : ℝ :=
  mmSet (Sh (n * M.L) Ξ) (SRs M.k (n * M.L) p Q0 ε δ Cu) fun Y Ru => Zc Y Ru.1 ω + fL M z Θ0 Y Ru
def F2 {n p : ℕ} (Ξ Q0 : Matrix (Fin M.k) (Fin M.k) ℝ) (Θ0 : Matrix (Fin M.s) (Fin M.k) ℝ) (ε δ Cu : ℝ) (z : Fin n → Fin M.L × Fin M.s → ℝ) (ω : Noise (n * M.L) p M.k → ℝ) : ℝ :=
  mmSet (Sh (n * M.L) Ξ) (SRs M.k (n * M.L) p Q0 ε δ Cu) fun Y Ru => PsiGor Y Ru.1 ω + fL M z Θ0 Y Ru

/-- Boundedness and concentration of the two values. -/
lemma val_conc {Ξ Q0 : Matrix (Fin M.k) (Fin M.k) ℝ} (hΞ : Ξ.PosDef) (Θ0 : Matrix (Fin M.s) (Fin M.k) ℝ) {ε δ Cu : ℝ} (hε : 0 < ε) (hCu : 0 ≤ Cu) :
    ∃ Kb > 0, ∀ {n p : ℕ}, 0 < n → 0 < p → (Sh (n * M.L) Ξ).Nonempty → (SRs M.k (n * M.L) p Q0 ε δ Cu).Nonempty → ∀ z : Fin n → Fin M.L × Fin M.s → ℝ,
      (∀ ω, ∃ Mb, ∀ Y ∈ Sh (n * M.L) Ξ, ∀ Ru ∈ SRs M.k (n * M.L) p Q0 ε δ Cu, |Zc Y Ru.1 ω + fL M z Θ0 Y Ru| ≤ Mb) ∧
      (∀ ω, ∃ Mb, ∀ Y ∈ Sh (n * M.L) Ξ, ∀ Ru ∈ SRs M.k (n * M.L) p Q0 ε δ Cu, |PsiGor Y Ru.1 ω + fL M z Θ0 Y Ru| ≤ Mb) ∧
      ∀ ε1 : ℝ, 0 ≤ ε1 →
        (gaussV 1).real {ω | ε1 * (n * M.L : ℕ) ≤ |F1 M (p := p) Ξ Q0 Θ0 ε δ Cu z ω - EV1u (Sh (n * M.L) Ξ) (SRs M.k (n * M.L) p Q0 ε δ Cu) (fL M z Θ0)|} ≤ 2 * exp (-(ε1 ^ 2 / (2 * Kb ^ 2) * (n * M.L : ℕ))) ∧
        (gaussV 1).real {ω | ε1 * (n * M.L : ℕ) ≤ |F2 M (p := p) Ξ Q0 Θ0 ε δ Cu z ω - EVs Ξ (SRs M.k (n * M.L) p Q0 ε δ Cu) (fL M z Θ0)|} ≤ 2 * exp (-(ε1 ^ 2 / (2 * Kb ^ 2) * (n * M.L : ℕ))) := by
  obtain ⟨B, hB⟩ := ((KRs_compact M.k Q0 ε δ).image (f := fun Q => trace Q) (by fun_prop)).bddAbove
  set Lm := max (trace Ξ) (max B 0)
  have hLm : 0 ≤ Lm := (le_max_right _ _).trans (le_max_right _ _)
  set Kb := 2 * ((M.k : ℝ) * Lm) + 1
  have hKb : 0 < Kb := by positivity
  refine ⟨Kb, hKb, fun {n p} hn hp hSh hSR z => ?_⟩
  have hN : 0 < n * M.L := Nat.mul_pos hn M.hL
  have hNr : (0 : ℝ) < ((n * M.L : ℕ) : ℝ) := Nat.cast_pos.2 hN
  have hww : ∀ w : Fin M.k → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hL : ∀ Y ∈ Sh (n * M.L) Ξ, ∀ w, w ⬝ᵥ (cg ((n * M.L : ℕ) : ℝ) Y Y *ᵥ w) ≤ Lm * (w ⬝ᵥ w) := fun Y hY w => by
    rw [cg_Sh hN hY]
    exact (quad_le_trace hΞ.posSemidef w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hww w))
  have hR : ∀ Ru ∈ SRs M.k (n * M.L) p Q0 ε δ Cu, ∀ w, w ⬝ᵥ (cg (p : ℝ) Ru.1 Ru.1 *ᵥ w) ≤ Lm * (w ⬝ᵥ w) := fun Ru h w =>
    (quad_le_trace (KRs_pd hε _ h.1).posSemidef w).trans (mul_le_mul_of_nonneg_right ((hB ⟨_, h.1, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))) (hww w))
  have hf : ∀ Y ∈ Sh (n * M.L) Ξ, ∀ Ru ∈ SRs M.k (n * M.L) p Q0 ε δ Cu, |fL M z Θ0 Y Ru| ≤ √((n * M.L : ℕ) * trace Ξ) * √(Cu ^ 2 * (n * M.L : ℕ)) + n * M.G := fun Y hY Ru h => by
    unfold fL
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, frob_eq_tr]
      refine (abs_frob_le _ _).trans (mul_le_mul (le_of_eq ?_) ?_ (nF_nonneg _) (Real.sqrt_nonneg _))
      · unfold nF; rw [Sh_frob hY]
      · unfold nF; rw [← sum_uM]; exact Real.sqrt_le_sqrt h.2
    · have := GS_bd M z (CS M z Θ0 + uM Ru.2)
      rw [abs_of_nonneg this.1]; exact this.2
  have i1 := mm_int_Z (ρ := Prod.fst) hN hp hLm hSh hSR hL hR hf
  have i2 := mm_int_P (ρ := Prod.fst) hN hp hLm hSh hSR hL hR hf
  refine ⟨i1.1, i2.1, fun ε1 hε1 => ?_⟩
  have hk1 : (M.k : ℝ) * Lm * √((n * M.L : ℕ) : ℝ) ≤ Kb * √((n * M.L : ℕ) : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have : 0 ≤ (M.k : ℝ) * Lm := by positivity
    simp only [Kb]; linarith
  have hk2 : 2 * ((M.k : ℝ) * Lm * √((n * M.L : ℕ) : ℝ)) ≤ Kb * √((n * M.L : ℕ) : ℝ) := by
    have : 0 ≤ √((n * M.L : ℕ) : ℝ) := Real.sqrt_nonneg _
    simp only [Kb]; nlinarith
  have hexp : -(ε1 * ((n * M.L : ℕ) : ℝ)) ^ 2 / (2 * (Kb * √((n * M.L : ℕ) : ℝ)) ^ 2) = -(ε1 ^ 2 / (2 * Kb ^ 2) * ((n * M.L : ℕ) : ℝ)) := by
    rw [mul_pow Kb, Real.sq_sqrt hNr.le]; field_simp
  have l1 : ∀ x y, |F1 M (p := p) Ξ Q0 Θ0 ε δ Cu z x - F1 M (p := p) Ξ Q0 Θ0 ε δ Cu z y| ≤ Kb * √((n * M.L : ℕ) : ℝ) * √(∑ i, (x i - y i) ^ 2) :=
    mmSet_euclid_lip hSh hSR i1.1 fun Y hY Ru h x y => by
      rw [add_sub_add_right_eq_sub]
      exact (Zc_lip hN hp hLm (hL Y hY) (hR Ru h) x y).trans (mul_le_mul_of_nonneg_right hk1 (Real.sqrt_nonneg _))
  have l2 : ∀ x y, |F2 M (p := p) Ξ Q0 Θ0 ε δ Cu z x - F2 M (p := p) Ξ Q0 Θ0 ε δ Cu z y| ≤ Kb * √((n * M.L : ℕ) : ℝ) * √(∑ i, (x i - y i) ^ 2) :=
    mmSet_euclid_lip hSh hSR i2.1 fun Y hY Ru h x y => by
      rw [add_sub_add_right_eq_sub]
      exact (PsiGor_lip hN hp hLm (hL Y hY) (hR Ru h) x y).trans (mul_le_mul_of_nonneg_right hk2 (Real.sqrt_nonneg _))
  have c1 := lip_conc (by positivity) l1 (show 0 ≤ ε1 * ((n * M.L : ℕ) : ℝ) by positivity)
  have c2 := lip_conc (by positivity) l2 (show 0 ≤ ε1 * ((n * M.L : ℕ) : ℝ) by positivity)
  rw [hexp] at c1 c2
  exact ⟨c1, c2⟩

/-- The Gaussian matrix in stacked form. -/
def Gm {n L p : ℕ} (G : (Fin n × Fin L) × Fin p → ℝ) : Matrix (Fin (n * L)) (Fin p) ℝ := fun i j => G (finProdFinEquiv.symm i, j)

/-- The bad event near `(Θ₀, Q₀)`. -/
def BadL {n p : ℕ} (δ : ℝ) (Θ0 : Matrix (Fin M.s) (Fin M.k) ℝ) (Q0 : Matrix (Fin M.k) (Fin M.k) ℝ) (c : ℝ) : Set ((Fin n → Fin M.L × Fin M.s → ℝ) × ((Fin n × Fin M.L) × Fin p → ℝ)) :=
  {q | ∃ (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (R : Matrix (Fin p) (Fin M.k) ℝ), ((∀ i b, |Θ i b - Θ0 i b| ≤ δ) ∧ ∀ i b, |(Rᵀ * R) i b - Q0 i b| ≤ δ) ∧
    GS M q.1 (CS M q.1 Θ + Gm q.2 * R) < c}

lemma continuous_g (Hs : Matrix (Fin M.L) (Fin M.ks) ℝ) : Continuous fun H : Matrix (Fin M.L) (Fin M.k) ℝ => M.g H Hs := by
  rw [continuous_iff_continuousAt]
  intro H0
  have h1 : Tendsto (fun H => M.Kc * (1 + √(fro2 H) + √(fro2 H0)) * √(fro2 (H - H0))) (𝓝 H0) (𝓝 0) := by
    have : Continuous fun H : Matrix (Fin M.L) (Fin M.k) ℝ => M.Kc * (1 + √(fro2 H) + √(fro2 H0)) * √(fro2 (H - H0)) := by
      unfold fro2; simp only [Matrix.sub_apply]; fun_prop
    have h := this.tendsto H0
    simpa [fro2] using h
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun H => ?_) h1)
  rw [Real.dist_eq]; exact M.glip H H0 Hs

lemma measurableSet_BadL {n p : ℕ} (δ : ℝ) (Θ0 : Matrix (Fin M.s) (Fin M.k) ℝ) (Q0 : Matrix (Fin M.k) (Fin M.k) ℝ) (c : ℝ) : MeasurableSet (BadL M (n := n) (p := p) δ Θ0 Q0 c) := by
  classical
  set T : Set (Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin p) (Fin M.k) ℝ) := {x | (∀ i b, |x.1 i b - Θ0 i b| ≤ δ) ∧ ∀ i b, |(x.2ᵀ * x.2) i b - Q0 i b| ≤ δ}
  obtain ⟨D, hDT, hDc, hDd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace T).exists_countable_dense_subset
  have e : BadL M (n := n) (p := p) δ Θ0 Q0 c = ⋃ x ∈ D, {q | GS M q.1 (CS M q.1 x.1 + Gm q.2 * x.2) < c} := by
    ext q
    simp only [BadL, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨Θ, R, hT, hlt⟩
      have hc : Continuous fun x : Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin p) (Fin M.k) ℝ => GS M q.1 (CS M q.1 x.1 + Gm q.2 * x.2) := by
        unfold GS
        refine continuous_finsetSum _ fun μ _ => Continuous.comp (g := fun H : Matrix (Fin M.L) (Fin M.k) ℝ => M.g H (HsK M (q.1 μ))) (f := fun x : Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin p) (Fin M.k) ℝ => blk (CS M q.1 x.1 + Gm q.2 * x.2) μ) (continuous_g M _) ?_
        refine continuous_pi fun l => continuous_pi fun b => ?_
        simp only [blk, CS, stk, Cz, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply]
        fun_prop
      have ho := (isOpen_lt hc continuous_const).mem_nhds (show (Θ, R) ∈ {x : Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin p) (Fin M.k) ℝ | GS M q.1 (CS M q.1 x.1 + Gm q.2 * x.2) < c} from hlt)
      obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_nhds.1 (hDd (show (Θ, R) ∈ T from hT)) _ ho
      exact ⟨x, hx2, hx1⟩
    · rintro ⟨x, hx, hlt⟩
      exact ⟨x.1, x.2, hDT hx, hlt⟩
  rw [e]
  refine MeasurableSet.biUnion hDc fun x _ => measurableSet_lt ?_ measurable_const
  unfold GS
  refine Finset.measurable_sum _ fun μ _ => ?_
  refine Measurable.comp (g := fun q : Matrix (Fin M.L) (Fin M.k) ℝ × Matrix (Fin M.L) (Fin M.ks) ℝ => M.g q.1 q.2)
    (f := fun q : (Fin n → Fin M.L × Fin M.s → ℝ) × ((Fin n × Fin M.L) × Fin p → ℝ) => (blk (CS M q.1 x.1 + Gm q.2 * x.2) μ, HsK M (q.1 μ))) M.gmeas (Measurable.prodMk ?_ ?_)
  · refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b => ?_
    simp only [blk, CS, stk, Cz, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, Gm]
    fun_prop
  · exact (measurable_HsK M).comp ((measurable_pi_apply μ).comp measurable_fst)

end KLin

end GaussianComparison.Attention
