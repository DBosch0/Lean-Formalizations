/-
Paper IV, `thm:lbk`: the matrix Gordon lower bound for the empirical risk with `k` columns.

**Status: proved** (assuming Panchenko's synchronization theorem, `SyncFact`, as in the paper).

Route: the local theorem (`KLin.local_lb`) at each point `(Θ₀, Q₀)`, a finite cover of the compact set of overlaps allowed by
the ridge, and the change of variables from the data to `(z, G)`.
-/
import FrozenCGMT.Attention.KLocalThm
import FrozenCGMT.Attention.AchGen

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped MatrixOrder

noncomputable section

namespace FrozenCGMT.Attention

open FrozenCGMT.Static FrozenCGMT.Gauss Explore
open FrozenCGMT.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

namespace KLin

variable (M : GenModel)

lemma fro2_trace {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : fro2 A = trace (Aᵀ * A) := by
  rw [fro2_eq, frob_eq_trace]

lemma ePotK_eq {α : ℝ} {Ξ : Matrix (Fin M.k) (Fin M.k) ℝ} (hΞ : Ξ.PosDef) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) {Q : Matrix (Fin M.k) (Fin M.k) ℝ} (hQ : Q.PosSemidef) :
    ePotK M α Ξ Θ Q = -√((M.L : ℝ) / α) * tS Ξ Q + I0 M Ξ Θ Q + M.lam / (2 * α) * (fro2 Θ + trace Q / M.σ ^ 2) := by
  unfold ePotK; rw [tS_symm hΞ.posSemidef hQ]; rfl

/-- The data as a function of `(z, G)`. -/
def xOf {n d : ℕ} (E : Matrix (Fin d) (Fin M.s) ℝ) {q : ℕ} (E' : Matrix (Fin d) (Fin q) ℝ) (y : (Fin n → Fin M.L × Fin M.s → ℝ) × ((Fin n × Fin M.L) × Fin q → ℝ)) : DataK M n d :=
  fun μ l i => M.σ * (∑ a, y.1 μ ((Equiv.refl _).symm (l, a)) * E i a + ∑ k, y.2 ((μ, l), k) * E' i k)

/-- The risk at `W = √d (EΘ + σ⁻¹E'R)`. -/
lemma risk_value {n d q : ℕ} (hd : 0 < d) {E : Matrix (Fin d) (Fin M.s) ℝ} {E' : Matrix (Fin d) (Fin q) ℝ} (hE : Eᵀ * E = 1) (hE2 : E'ᵀ * E' = 1) (hE3 : Eᵀ * E' = 0)
    (y : (Fin n → Fin M.L × Fin M.s → ℝ) × ((Fin n × Fin M.L) × Fin q → ℝ)) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (R : Matrix (Fin q) (Fin M.k) ℝ) :
    riskK M E (xOf M E E' y) (√(d : ℝ) • (E * Θ + (M.σ)⁻¹ • (E' * R))) =
      (n : ℝ)⁻¹ * GS M y.1 (CS M y.1 Θ + Gm y.2 * R) + (n : ℝ)⁻¹ * (M.lam / 2 * (d * (fro2 Θ + trace (Rᵀ * R) / M.σ ^ 2))) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
  have hσ := M.hσ
  set W : Matrix (Fin d) (Fin M.k) ℝ := √(d : ℝ) • (E * Θ + (M.σ)⁻¹ • (E' * R)) with hWdef
  set x : DataK M n d := xOf M E E' y with hx
  have hxm : ∀ μ, x μ = M.σ • (Matrix.of (fun l a => y.1 μ (l, a)) * Eᵀ + Matrix.of (fun l k => y.2 ((μ, l), k)) * E'ᵀ) := fun μ => by
    ext l i; simp [hx, xOf, Matrix.mul_apply]
  have hE3' : E'ᵀ * E = 0 := by
    have := congrArg Matrix.transpose hE3
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  have hxE : ∀ μ, x μ * E = M.σ • Matrix.of (fun l a => y.1 μ (l, a)) := fun μ => by
    rw [hxm, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hE, hE3', Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hxE' : ∀ μ, x μ * E' = M.σ • Matrix.of (fun l k => y.2 ((μ, l), k)) := fun μ => by
    rw [hxm, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hE2, hE3, Matrix.mul_one, Matrix.mul_zero, zero_add]
  have hEW : Eᵀ * W = √(d : ℝ) • Θ := by
    rw [hWdef, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE, hE3, Matrix.one_mul, Matrix.zero_mul, smul_zero, add_zero]
  have hf : ∀ μ, fieldsK M E W (x μ) = blk (CS M y.1 Θ + Gm y.2 * R) μ := fun μ => by
    have h1 : x μ * W = √(d : ℝ) • (M.σ • (Matrix.of (fun l a => y.1 μ (l, a)) * Θ) + Matrix.of (fun l k => y.2 ((μ, l), k)) * R) := by
      rw [hWdef, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hxE, hxE', Matrix.smul_mul, Matrix.smul_mul, smul_smul,
        inv_mul_cancel₀ hσ.ne', one_smul]
    have h2 : Matrix.of (fun l c => ((E *ᵥ M.a l) ᵥ* W) c) = √(d : ℝ) • (Matrix.of (fun l i => M.a l i) * Θ) := by
      ext l c
      have h3 : (E *ᵥ M.a l) ᵥ* W = M.a l ᵥ* (Eᵀ * W) := by
        rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
      rw [Matrix.of_apply, h3, hEW, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
      simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h4 : blk (Gm y.2 * R) μ = Matrix.of (fun l k => y.2 ((μ, l), k)) * R := by
      ext l b
      simp only [blk, Matrix.mul_apply, Gm, Equiv.symm_apply_apply, Matrix.of_apply]
    rw [fieldsK, h1, h2, ← smul_add, smul_smul, inv_mul_cancel₀ hsd.ne', one_smul, blk_add, h4, CS, blk_stk]
    ext l b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Cz, smul_eq_mul, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]
    ring
  have ht : ∀ μ, tfieldsK M E (x μ) = HsK M (y.1 μ) := fun μ => by
    rw [tfieldsK, hxE]
    ext l b
    simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, HsK, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hW : fro2 W = d * (fro2 Θ + trace (Rᵀ * R) / M.σ ^ 2) := by
    have h1 : Wᵀ * W = (d : ℝ) • (Θᵀ * Θ + (M.σ ^ 2)⁻¹ • (Rᵀ * R)) := by
      have h2 : ((E * Θ + (M.σ)⁻¹ • (E' * R))ᵀ * (E * Θ + (M.σ)⁻¹ • (E' * R))) = Θᵀ * Θ + (M.σ ^ 2)⁻¹ • (Rᵀ * R) := by
        rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        have a1 : Θᵀ * Eᵀ * (E * Θ) = Θᵀ * Θ := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hE, Matrix.one_mul]
        have a2 : Θᵀ * Eᵀ * ((M.σ)⁻¹ • (E' * R)) = 0 := by
          rw [Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hE3, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
        have a3 : ((M.σ)⁻¹ • (Rᵀ * E'ᵀ)) * (E * Θ) = 0 := by
          rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E'ᵀ, hE3', Matrix.zero_mul, Matrix.mul_zero, smul_zero]
        have a4 : ((M.σ)⁻¹ • (Rᵀ * E'ᵀ)) * ((M.σ)⁻¹ • (E' * R)) = (M.σ ^ 2)⁻¹ • (Rᵀ * R) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc E'ᵀ, hE2, Matrix.one_mul, ← mul_inv, ← pow_two]
        rw [a1, a2, a3, a4]; simp
      rw [hWdef, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2, Real.mul_self_sqrt hd0.le]
    rw [fro2_trace, h1, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, ← fro2_trace]
    simp only [smul_eq_mul]
    ring
  rw [riskK, hW, mul_add]
  congr 2
  exact Finset.sum_congr rfl fun μ _ => by rw [hf, ht]

/-- Every `W` has the form of `risk_value`. -/
lemma W_form {d q : ℕ} (hd : 0 < d) {E : Matrix (Fin d) (Fin M.s) ℝ} {E' : Matrix (Fin d) (Fin q) ℝ} (hE1 : E * Eᵀ + E' * E'ᵀ = 1) (W : Matrix (Fin d) (Fin M.k) ℝ) :
    W = √(d : ℝ) • (E * ThOvK M E W + (M.σ)⁻¹ • (E' * ((M.σ * (√(d : ℝ))⁻¹) • (E'ᵀ * W)))) := by
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hσ := M.hσ
  have e1 : (M.σ)⁻¹ * (M.σ * (√(d : ℝ))⁻¹) = (√(d : ℝ))⁻¹ := by field_simp
  rw [ThOvK, Matrix.mul_smul, Matrix.mul_smul, smul_smul, e1, ← smul_add, smul_smul, mul_inv_cancel₀ hsd.ne', one_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, hE1, Matrix.one_mul]

/-! ### Measurability of the minimal risk -/

lemma continuous_riskK_W {n d : ℕ} (E : Matrix (Fin d) (Fin M.s) ℝ) (x : DataK M n d) : Continuous fun W : Matrix (Fin d) (Fin M.k) ℝ => riskK M E x W := by
  have h1 : ∀ μ, Continuous fun W : Matrix (Fin d) (Fin M.k) ℝ => fieldsK M E W (x μ) := fun μ => by
    refine continuous_pi fun l => continuous_pi fun b => ?_
    simp only [fieldsK, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, smul_eq_mul]
    fun_prop
  have h2 : Continuous fun W : Matrix (Fin d) (Fin M.k) ℝ => fro2 W := by unfold fro2; fun_prop
  unfold riskK
  exact ((continuous_finsetSum _ fun μ _ => (continuous_g M _).comp (h1 μ)).add (h2.const_mul _)).const_mul _

lemma measurable_riskK_x {n d : ℕ} (E : Matrix (Fin d) (Fin M.s) ℝ) (W : Matrix (Fin d) (Fin M.k) ℝ) : Measurable fun x : DataK M n d => riskK M E x W := by
  unfold riskK
  refine ((Finset.measurable_sum _ fun μ _ => ?_).add_const _).const_mul _
  have hx : ∀ l i, Measurable fun x : DataK M n d => x μ l i := fun l i => (measurable_pi_apply i).comp ((measurable_pi_apply l).comp (measurable_pi_apply μ))
  refine Measurable.comp (g := fun q : Matrix (Fin M.L) (Fin M.k) ℝ × Matrix (Fin M.L) (Fin M.ks) ℝ => M.g q.1 q.2) (f := fun x : DataK M n d => (fieldsK M E W (x μ), tfieldsK M E (x μ))) M.gmeas (Measurable.prodMk ?_ ?_)
  · refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b => ?_
    simp only [fieldsK, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, smul_eq_mul]
    exact ((Finset.measurable_sum _ fun i _ => (hx l i).mul_const _).add_const _).const_mul _
  · refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b => ?_
    simp only [tfieldsK, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun c _ => (Finset.measurable_sum _ fun i _ => (hx l i).mul_const _).mul_const _

lemma minRiskK_le {n d : ℕ} (E : Matrix (Fin d) (Fin M.s) ℝ) (x : DataK M n d) {S : Set (Matrix (Fin d) (Fin M.k) ℝ)} {W : Matrix (Fin d) (Fin M.k) ℝ} (hW : W ∈ S) : minRiskK M E x S ≤ riskK M E x W :=
  csInf_le ⟨0, by rintro _ ⟨W', _, rfl⟩; exact riskK_nonneg M _ _ _⟩ (Set.mem_image_of_mem _ hW)

lemma minRiskK_nonneg {n d : ℕ} (E : Matrix (Fin d) (Fin M.s) ℝ) (x : DataK M n d) (S : Set (Matrix (Fin d) (Fin M.k) ℝ)) : 0 ≤ minRiskK M E x S :=
  Real.sInf_nonneg (by rintro _ ⟨W', _, rfl⟩; exact riskK_nonneg M _ _ _)

lemma measurable_minRiskK {n d : ℕ} (E : Matrix (Fin d) (Fin M.s) ℝ) {S : Set (Matrix (Fin d) (Fin M.k) ℝ)} (hS : S.Nonempty) : Measurable fun x : DataK M n d => minRiskK M E x S := by
  obtain ⟨D, hDS, hDc, hDd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  refine measurable_of_Iio fun c => ?_
  have h : (fun x : DataK M n d => minRiskK M E x S) ⁻¹' Set.Iio c = ⋃ W ∈ D, {x | riskK M E x W < c} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hx
      obtain ⟨_, ⟨W, hW, rfl⟩, hh⟩ := exists_lt_of_csInf_lt (hS.image _) hx
      have ho := (isOpen_lt (continuous_riskK_W M E x) continuous_const).mem_nhds (show W ∈ {W | riskK M E x W < c} from hh)
      obtain ⟨W', h1, h2⟩ := mem_closure_iff_nhds.1 (hDd hW) _ ho
      exact ⟨W', h2, h1⟩
    · rintro ⟨W, hW, hh⟩; exact (minRiskK_le M E x (hDS hW)).trans_lt hh
  rw [h]
  exact MeasurableSet.biUnion hDc fun W _ => measurableSet_lt (measurable_riskK_x M E W) measurable_const

lemma integrable_minRiskK {n d : ℕ} (hn : 0 < n) (E : Matrix (Fin d) (Fin M.s) ℝ) {S : Set (Matrix (Fin d) (Fin M.k) ℝ)} (hS : S.Nonempty) : Integrable (fun x : DataK M n d => minRiskK M E x S) (dataLawK M n d) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨W, hW⟩ := hS
  refine Integrable.of_bound (measurable_minRiskK M E ⟨W, hW⟩).aestronglyMeasurable ((n : ℝ)⁻¹ * (n * M.G + M.lam / 2 * fro2 W)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (minRiskK_nonneg M E x S)]
  refine (minRiskK_le M E x hW).trans ?_
  unfold riskK
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
  exact (Finset.sum_le_sum fun μ _ => (M.gbd _ _).2).trans (by simp)

/-! ### The ridge -/

lemma ridge_low {α lam σ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) {n d : ℕ → ℕ} (hS : Sizes α n d) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ F T : ℝ, 0 ≤ F → 0 ≤ T → (n j : ℝ)⁻¹ * (lam / 2 * (d j * (F + T / σ ^ 2))) < c →
      F ≤ 4 * α * c / lam ∧ T ≤ σ ^ 2 * (4 * α * c / lam) ∧ lam / (2 * α) * (F + T / σ ^ 2) - ε ≤ (n j : ℝ)⁻¹ * (lam / 2 * (d j * (F + T / σ ^ 2))) := by
  set B := 4 * α * c / lam with hB
  have hB0 : 0 < B := by positivity
  have hr : Tendsto (fun j => (d j : ℝ) / n j) atTop (𝓝 α⁻¹) := (hS.ratio.inv₀ hα.ne').congr fun j => by simp [inv_div]
  have hα' : 0 < α⁻¹ := inv_pos.2 hα
  set η := min (α⁻¹ / 2) (2 * ε / (lam * B))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [hr.eventually (lt_mem_nhds (show α⁻¹ - η < α⁻¹ by linarith))] with j hj F T hF hT h
  set ρ := (d j : ℝ) / n j
  have hη1 : η ≤ α⁻¹ / 2 := min_le_left _ _
  have hη2 : η * (lam * B) ≤ 2 * ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set x := F + T / σ ^ 2 with hx
  have hT' : 0 ≤ T / σ ^ 2 := by positivity
  have hx0 : 0 ≤ x := by positivity
  have e : (n j : ℝ)⁻¹ * (lam / 2 * (d j * x)) = lam / 2 * ρ * x := by simp only [ρ]; ring
  rw [e] at h ⊢
  have hxB : x ≤ B := by
    have h1 : lam / 2 * (α⁻¹ / 2) * x ≤ lam / 2 * ρ * x := by gcongr; linarith
    have h2 : lam / 2 * (α⁻¹ / 2) * x ≤ lam / 2 * (α⁻¹ / 2) * B := by
      have : lam / 2 * (α⁻¹ / 2) * B = c := by rw [hB]; field_simp; norm_num
      linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  refine ⟨by linarith, ?_, ?_⟩
  · have : T / σ ^ 2 ≤ B := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  · have h1 : lam / 2 * (α⁻¹ - η) * x ≤ lam / 2 * ρ * x := by gcongr
    have h2 : lam / 2 * η * x ≤ lam / 2 * η * B := by gcongr
    have h3 : lam / (2 * α) * x = lam / 2 * α⁻¹ * x := by field_simp
    rw [h3]
    nlinarith

/-- **The lower bound in probability.** -/
theorem lbk_prob (hsync : SyncFact) {α : ℝ} {n d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (d j)) (Fin M.s) ℝ} (hS : GenSeq M α n d E) {C : Set (Matrix (Fin M.s) (Fin M.k) ℝ)} (hC : IsClosed C) (hne : C.Nonempty)
    {Ξ : Matrix (Fin M.k) (Fin M.k) ℝ} (hΞ : Ξ.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ProbTo1 (fun j => dataLawK M (n j) (d j)) fun j => {x | eKC M α Ξ C - ε ≤ minRiskK M (E j) x {W | ThOvK M (E j) W ∈ C}} := by
  classical
  by_cases hc : eKC M α Ξ C - ε ≤ 0
  · refine tendsto_const_nhds.congr fun j => ?_
    have : {x : DataK M (n j) (d j) | eKC M α Ξ C - ε ≤ minRiskK M (E j) x {W | ThOvK M (E j) W ∈ C}} = Set.univ := Set.eq_univ_of_forall fun x => hc.trans (minRiskK_nonneg M _ _ _)
    beta_reduce; rw [this, probReal_univ]
  push Not at hc
  set c := eKC M α Ξ C - ε with hcdef
  have hα := hS.hα
  have hbdd : BddBelow {v | ∃ Θ Qw, Θ ∈ C ∧ Qw.PosSemidef ∧ v = ePotK M α Ξ Θ Qw} := by
    by_contra h
    have : eKC M α Ξ C = 0 := Real.sInf_of_not_bddBelow h
    linarith
  have hle : ∀ Θ ∈ C, ∀ Q : Matrix (Fin M.k) (Fin M.k) ℝ, Q.PosSemidef → eKC M α Ξ C ≤ ePotK M α Ξ Θ Q := fun Θ hΘ Q hQ => csInf_le hbdd ⟨Θ, Q, hΘ, hQ, rfl⟩
  choose E' hE1 hE2 hE3 using fun j => exists_compl (E j) (hS.orth j)
  obtain ⟨hn, hq, hρ0⟩ := sizes_sub hα hS.sizes M.s
  have hρ : Tendsto (fun j => ((d j - M.s : ℕ) : ℝ) / n j) atTop (𝓝 α⁻¹) := by
    have h := hρ0.pow 2
    rw [inv_pow, Real.sq_sqrt hα.le] at h
    exact h.congr fun j => by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  set B := 4 * α * c / M.lam
  -- the compact set
  set K1 : Set (Matrix (Fin M.s) (Fin M.k) ℝ) := {Θ | Θ ∈ C ∧ fro2 Θ ≤ B}
  set K2 : Set (Matrix (Fin M.k) (Fin M.k) ℝ) := {Q | Q.PosSemidef ∧ trace Q ≤ M.σ ^ 2 * B}
  have hcf : Continuous fun Θ : Matrix (Fin M.s) (Fin M.k) ℝ => fro2 Θ := by unfold fro2; fun_prop
  have hct : Continuous fun Q : Matrix (Fin M.k) (Fin M.k) ℝ => trace Q := by fun_prop
  have hK1 : IsCompact K1 := compact_mat (B := √B) (hC.inter (isClosed_le hcf continuous_const)) fun Θ h i b => by
    refine Real.abs_le_sqrt ((entry_sq_le_frob Θ i b).trans ?_)
    rw [← fro2_eq]; exact h.2
  have hK2 : IsCompact K2 := compact_mat (B := M.σ ^ 2 * B) ((isClosed_psd M.k).inter (isClosed_le hct continuous_const)) fun Q h i b => (entry_le_trace h.1 i b).trans h.2
  have hK := hK1.prod hK2
  -- the ridge function
  set Rg : Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin M.k) (Fin M.k) ℝ → ℝ := fun x => M.lam / (2 * α) * (fro2 x.1 + trace x.2 / M.σ ^ 2) with hRg
  have hRgc : Continuous Rg := by
    have h1 := hcf.comp (continuous_fst (X := Matrix (Fin M.s) (Fin M.k) ℝ) (Y := Matrix (Fin M.k) (Fin M.k) ℝ))
    have h2 := hct.comp (continuous_snd (X := Matrix (Fin M.s) (Fin M.k) ℝ) (Y := Matrix (Fin M.k) (Fin M.k) ℝ))
    exact (h1.add (h2.div_const _)).const_mul _
  set V : Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin M.k) (Fin M.k) ℝ → ℝ := fun x => -√((M.L : ℝ) / α) * tS Ξ x.2 + I0 M Ξ x.1 x.2 with hV
  have hloc : ∀ x : Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin M.k) (Fin M.k) ℝ, ∃ δ > 0, x ∈ K1 ×ˢ K2 →
      Tendsto (fun j => ((zL M (n j)).prod (gaussV (E := (Fin (n j) × Fin M.L) × Fin (d j - M.s)) 1)).real (BadL M δ x.1 x.2 (n j * (V x - ε / 4)))) atTop (𝓝 0) := fun x => by
    by_cases hx : x ∈ K1 ×ˢ K2
    · obtain ⟨δ, hδ, h⟩ := local_lb M hsync hα hΞ hx.2.1 x.1 hn hq hρ (show 0 < ε / 4 by positivity)
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose δ hδ hδb using hloc
  set U : Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin M.k) (Fin M.k) ℝ → Set (Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin M.k) (Fin M.k) ℝ) := fun x =>
    {y | ((∀ i b, |y.1 i b - x.1 i b| ≤ δ x) ∧ ∀ i b, |y.2 i b - x.2 i b| ≤ δ x) ∧ Rg x - ε / 4 ≤ Rg y}
  have hU : ∀ x ∈ K1 ×ˢ K2, U x ∈ 𝓝 x := fun x _ => by
    have h1 : ∀ᶠ y : Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin M.k) (Fin M.k) ℝ in 𝓝 x, ∀ i b, |y.1 i b - x.1 i b| ≤ δ x := by
      refine eventually_all.2 fun i => eventually_all.2 fun b => ?_
      have hc : Continuous fun y : Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin M.k) (Fin M.k) ℝ => |y.1 i b - x.1 i b| := by fun_prop
      exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa using hδ x))).mono fun _ h => le_of_lt h
    have h2 : ∀ᶠ y : Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin M.k) (Fin M.k) ℝ in 𝓝 x, ∀ i b, |y.2 i b - x.2 i b| ≤ δ x := by
      refine eventually_all.2 fun i => eventually_all.2 fun b => ?_
      have hc : Continuous fun y : Matrix (Fin M.s) (Fin M.k) ℝ × Matrix (Fin M.k) (Fin M.k) ℝ => |y.2 i b - x.2 i b| := by fun_prop
      exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa using hδ x))).mono fun _ h => le_of_lt h
    have h3 := (hRgc.continuousAt (x := x)).eventually (lt_mem_nhds (show Rg x - ε / 4 < Rg x by linarith))
    filter_upwards [h1, h2, h3] with y a1 a2 a3 using ⟨⟨a1, a2⟩, a3.le⟩
  obtain ⟨T, hT, hcov⟩ := hK.elim_nhds_subcover U hU
  -- the good event
  have hbad := tendsto_biUnion0 (μ := fun j => (zL M (n j)).prod (gaussV (E := (Fin (n j) × Fin M.L) × Fin (d j - M.s)) 1)) T (A := fun x j => BadL M (δ x) x.1 x.2 (n j * (V x - ε / 4))) fun x hx => hδb x (hT x hx)
  have hgood : ProbTo1 (fun j => (zL M (n j)).prod (gaussV (E := (Fin (n j) × Fin M.L) × Fin (d j - M.s)) 1)) fun j => (⋃ x ∈ T, BadL M (n := n j) (p := d j - M.s) (δ x) x.1 x.2 (n j * (V x - ε / 4)))ᶜ := by
    have h := hbad.const_sub 1
    rw [sub_zero] at h
    exact h.congr fun j => (probReal_compl_eq_one_sub (Finset.measurableSet_biUnion _ fun x _ => measurableSet_BadL M _ _ _ _)).symm
  refine probTo1_push (fun j => mp_data (L := M.L) (n := n j) M.σ (Equiv.refl _) (E j) (E' j) (hE1 j)) hgood ?_
  filter_upwards [ridge_low hα M.hlam M.hσ hS.sizes hc (show 0 < ε / 4 by positivity)] with j hrid y hy
  have hd0 := (hS.sizes.pos j).2
  have hn0 := (hS.sizes.pos j).1
  have hnr : (0 : ℝ) < n j := Nat.cast_pos.2 hn0
  have hSne : {W | ThOvK M (E j) W ∈ C}.Nonempty := by
    obtain ⟨Θ, hΘ⟩ := hne
    refine ⟨√(d j : ℝ) • (E j * Θ), ?_⟩
    have hsd : 0 < √(d j : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hd0)
    show ThOvK M (E j) _ ∈ C
    rwa [ThOvK, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hsd.ne', one_smul, ← Matrix.mul_assoc, hS.orth, Matrix.one_mul]
  show c ≤ minRiskK M (E j) (xOf M (E j) (E' j) y) _
  refine le_csInf (hSne.image _) ?_
  rintro _ ⟨W, hW, rfl⟩
  by_contra hlt
  push Not at hlt
  rw [W_form M hd0 (hE1 j) W, risk_value M hd0 (hS.orth j) (hE2 j) (hE3 j)] at hlt
  set Θ := ThOvK M (E j) W
  set R := (M.σ * (√(d j : ℝ))⁻¹) • ((E' j)ᵀ * W)
  have hGS0 : 0 ≤ (n j : ℝ)⁻¹ * GS M y.1 (CS M y.1 Θ + Gm y.2 * R) := mul_nonneg (by positivity) (GS_bd M _ _).1
  have hF0 : 0 ≤ fro2 Θ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRp : (Rᵀ * R).PosSemidef := gram_psd R
  obtain ⟨r1, r2, r3⟩ := hrid (fro2 Θ) (trace (Rᵀ * R)) hF0 hRp.trace_nonneg (by linarith)
  have hmem : (Θ, Rᵀ * R) ∈ K1 ×ˢ K2 := ⟨⟨hW, r1⟩, ⟨hRp, r2⟩⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (hcov hmem)
  obtain ⟨hxT, ⟨hx1, hx2⟩⟩ := Set.mem_iUnion.1 hx
  have hge : (n j : ℝ) * (V x - ε / 4) ≤ GS M y.1 (CS M y.1 Θ + Gm y.2 * R) := by
    by_contra h
    push Not at h
    exact hy (Set.mem_biUnion (Finset.mem_coe.2 hxT) ⟨Θ, R, hx1, h⟩)
  rw [← le_inv_mul_iff₀ hnr] at hge
  have hxK := hT x hxT
  have hp := hle x.1 hxK.1.1 x.2 hxK.2.1
  rw [ePotK_eq M hΞ x.1 hxK.2.1] at hp
  change Rg x - ε / 4 ≤ M.lam / (2 * α) * (fro2 Θ + trace (Rᵀ * R) / M.σ ^ 2) at hx2
  change eKC M α Ξ C ≤ V x + Rg x at hp
  linarith

end KLin

/-- **`thm:lbk`** (lower bound with `k` columns; modulo synchronization): for every `Ξ ≻ 0`, `liminf E min_{Θ(W) ∈ C} 𝓛̃_n ≥ e_k(Ξ; C)`. -/
theorem thm_lbk (M : GenModel) (hsync : FrozenCGMT.Static.SyncFact) {α : ℝ} {n d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (d j)) (Fin M.s) ℝ}
    (hS : GenSeq M α n d E) {C : Set (Matrix (Fin M.s) (Fin M.k) ℝ)} (hC : IsClosed C) (hne : C.Nonempty)
    (Ξ : Matrix (Fin M.k) (Fin M.k) ℝ) (hΞ : Ξ.PosDef) :
    LiminfGe (fun j => ∫ x, minRiskK M (E j) x {W | ThOvK M (E j) W ∈ C} ∂dataLawK M (n j) (d j)) (eKC M α Ξ C) := by
  intro ε hε
  by_cases hc : eKC M α Ξ C - ε ≤ 0
  · exact Eventually.of_forall fun j => hc.trans (integral_nonneg fun x => KLin.minRiskK_nonneg M _ _ _)
  push Not at hc
  have h := KLin.lbk_prob M hsync hS hC hne hΞ (show 0 < ε / 2 by positivity)
  set c := eKC M α Ξ C - ε / 2 with hcd
  have hc0 : 0 < c := by linarith
  have h1 := Tendsto.const_mul c h
  rw [mul_one] at h1
  filter_upwards [h1.eventually (lt_mem_nhds (show c - ε / 2 < c by linarith))] with j hj
  have hd0 := (hS.sizes.pos j).2
  have hSne : {W | ThOvK M (E j) W ∈ C}.Nonempty := by
    obtain ⟨Θ, hΘ⟩ := hne
    refine ⟨√(d j : ℝ) • (E j * Θ), ?_⟩
    have hsd : 0 < √(d j : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hd0)
    show ThOvK M (E j) _ ∈ C
    rwa [ThOvK, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hsd.ne', one_smul, ← Matrix.mul_assoc, hS.orth, Matrix.one_mul]
  have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => KLin.minRiskK_nonneg M (E j) x {W | ThOvK M (E j) W ∈ C}) (KLin.integrable_minRiskK M (hS.sizes.pos j).1 (E j) hSne) c
  change c * (dataLawK M (n j) (d j)).real _ ≤ _ at h2
  linarith

end FrozenCGMT.Attention
