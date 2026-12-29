/-
Paper IV, `app:ubk`: the achievability theorem for the risk of a general layer.

**Status: proved.** `ach_riskK`: every field law `C(z;Θ) + Σ_j C_{·j}(V_j/√α + g_j)` built from orthonormal adapted functions
`V_j` gives an upper bound on `min 𝓛̃_n`, with ridge cost `(λ/(2α))(|Θ|_F² + |C|²/σ²)`.
-/
import GaussianComparison.Attention.AchRisk
import GaussianComparison.Attention.General

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

noncomputable section

namespace GaussianComparison.Attention

namespace Explore

/-- Completing an orthonormal frame. -/
lemma exists_compl {d s : ℕ} (E : Matrix (Fin d) (Fin s) ℝ) (hE : Eᵀ * E = 1) :
    ∃ E' : Matrix (Fin d) (Fin (d - s)) ℝ, E * Eᵀ + E' * E'ᵀ = 1 ∧ E'ᵀ * E' = 1 ∧ Eᵀ * E' = 0 := by
  classical
  have hon : Orthonormal ℝ (fun i : Fin s => (WithLp.toLp 2 (fun k => E k i) : EuclideanSpace ℝ (Fin d))) := by
    rw [orthonormal_iff_ite]
    intro i j
    have := congrFun (congrFun hE i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  have hsd : s ≤ d := by
    have := hon.linearIndependent.fintype_card_le_finrank
    simpa using this
  let v : Fin s ⊕ Fin (d - s) → EuclideanSpace ℝ (Fin d) := Sum.elim (fun i => WithLp.toLp 2 (fun k => E k i)) (fun _ => 0)
  have hv : Orthonormal ℝ ((Set.range (Sum.inl : Fin s → Fin s ⊕ Fin (d - s))).restrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    have := orthonormal_iff_ite.1 hon i j
    simpa [v, Set.restrict, Subtype.ext_iff] using this
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp; omega)
  have h2 : ∀ i' : Fin s, b (Sum.inl i') = WithLp.toLp 2 (fun k => E k i') := fun i' => hb _ (Set.mem_range_self i')
  refine ⟨Matrix.of fun k i => b (Sum.inr i) k, ?_, ?_, ?_⟩
  · ext i j
    have h1 := b.sum_inner_mul_inner (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    rw [Fintype.sum_sum_type] at h1
    simp only [h2, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul] at h1
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    simpa [eq_comm] using h1
  · ext i j
    have h1 := orthonormal_iff_ite.1 b.orthonormal (Sum.inr i) (Sum.inr j)
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Sum.inr.injEq] at h1
    rw [← h1, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  · ext i j
    have h1 := orthonormal_iff_ite.1 b.orthonormal (Sum.inl i) (Sum.inr j)
    rw [h2 i, if_neg (by simp)] at h1
    rw [Matrix.mul_apply, Matrix.zero_apply, ← h1, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

lemma probTo1_push {Ω Ω' : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] [∀ j, MeasurableSpace (Ω' j)] {μ : ∀ j, Measure (Ω j)}
    {ν : ∀ j, Measure (Ω' j)} [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)] {g : ∀ j, Ω j → Ω' j}
    (hg : ∀ j, MeasurePreserving (g j) (μ j) (ν j)) {A : ∀ j, Set (Ω j)} {S : ∀ j, Set (Ω' j)} (hA : ProbTo1 μ A)
    (hAS : ∀ᶠ j in atTop, ∀ ω ∈ A j, g j ω ∈ S j) : ProbTo1 ν S := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds ?_ (Eventually.of_forall fun j => measureReal_le_one)
  filter_upwards [hAS] with j hj
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have := Measure.le_map_apply (μ := μ j) (hg j).measurable.aemeasurable (S j)
  rw [(hg j).map_eq] at this
  have hsub : A j ⊆ g j ⁻¹' S j := fun ω hω => hj ω hω
  exact (measure_mono hsub).trans this

/-- The ridge term. -/
lemma ridge_ev {α lam σ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) {n d : ℕ → ℕ} (hS : Sizes α n d) (F Q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ∀ᶠ j in atTop, ∀ I Rs v : ℝ, v ≤ I + ε' → Rs ≤ Q + ε' →
      v + (n j : ℝ)⁻¹ * (lam / 2 * (d j * (F + Rs / σ ^ 2))) ≤ I + lam / (2 * α) * (F + Q / σ ^ 2) + ε := by
  set c := lam / (2 * α) / σ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨ε / 2 / (1 + c), by positivity, ?_⟩
  set ε' := ε / 2 / (1 + c) with hε'
  have h1 : ε' + c * ε' = ε / 2 := by rw [hε']; field_simp
  have hr : Tendsto (fun j => (d j : ℝ) / n j) atTop (𝓝 α⁻¹) := (hS.ratio.inv₀ hα.ne').congr fun j => by simp [inv_div]
  have h2 : Tendsto (fun j => lam / 2 * ((d j : ℝ) / n j) * (F + (Q + ε') / σ ^ 2)) atTop (𝓝 (lam / 2 * α⁻¹ * (F + (Q + ε') / σ ^ 2))) :=
    (hr.const_mul _).mul_const _
  have h3 : lam / 2 * α⁻¹ * (F + (Q + ε') / σ ^ 2) = lam / (2 * α) * (F + Q / σ ^ 2) + c * ε' := by rw [hc]; field_simp; ring
  rw [h3] at h2
  filter_upwards [h2.eventually (ge_mem_nhds (show lam / (2 * α) * (F + Q / σ ^ 2) + c * ε' < lam / (2 * α) * (F + Q / σ ^ 2) + c * ε' + ε / 2 by linarith))]
    with j hj I Rs v hv hR
  have h4 : (n j : ℝ)⁻¹ * (lam / 2 * (d j * (F + Rs / σ ^ 2))) ≤ lam / 2 * ((d j : ℝ) / n j) * (F + (Q + ε') / σ ^ 2) := by
    have : (n j : ℝ)⁻¹ * (lam / 2 * (d j * (F + Rs / σ ^ 2))) = lam / 2 * ((d j : ℝ) / n j) * (F + Rs / σ ^ 2) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    gcongr
  linarith

lemma sizes_sub {α : ℝ} (hα : 0 < α) {n d : ℕ → ℕ} (hS : Sizes α n d) (s : ℕ) :
    Tendsto n atTop atTop ∧ Tendsto (fun j => d j - s) atTop atTop ∧
      Tendsto (fun j => √((d j - s : ℕ) : ℝ) / √(n j : ℝ)) atTop (𝓝 (√α)⁻¹) := by
  have hd := hS.tend
  have hdr : Tendsto (fun j => (d j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hn : Tendsto n atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 ((hS.ratio.pos_mul_atTop hα hdr).congr fun j => ?_)
    have : (d j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hS.pos j).2).ne'
    field_simp
  refine ⟨hn, (tendsto_sub_atTop_nat s).comp hd, ?_⟩
  have h1 : Tendsto (fun j => ((d j - s : ℕ) : ℝ) / n j) atTop (𝓝 α⁻¹) := by
    have hr : Tendsto (fun j => (d j : ℝ) / n j) atTop (𝓝 α⁻¹) := (hS.ratio.inv₀ hα.ne').congr fun j => by simp [inv_div]
    have h2 : Tendsto (fun j => (s : ℝ) / n j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    have h3 := hr.sub h2
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hd.eventually_ge_atTop s] with j hj
    rw [Nat.cast_sub hj]; ring
  have h4 := h1.sqrt
  rw [Real.sqrt_inv] at h4
  exact h4.congr fun j => Real.sqrt_div' _ (Nat.cast_nonneg _)

section Gen

variable (M : GenModel)

/-- The loss as a function of `z` and the orthogonal part of the fields. -/
def phiK (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (z : Fin M.L × Fin M.s → ℝ) (H : Fin M.L → Fin M.k → ℝ) : ℝ :=
  M.g (Cz M z Θ + Matrix.of H) (HsK M z)

lemma measurable_Cz (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) : Measurable fun z => Cz M z Θ := by
  refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun c => ?_
  simp only [Cz, Matrix.of_apply]; fun_prop

lemma measurable_HsK : Measurable fun z => HsK M z := by
  refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun c => ?_
  simp only [HsK, Matrix.of_apply]; fun_prop

lemma testFn_phiK (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) : TestFn (gaussV (E := Fin M.L × Fin M.s) 1) (phiK M Θ) where
  meas := by
    refine M.gmeas.comp (Measurable.prodMk ?_ ((measurable_HsK M).comp measurable_fst))
    exact measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun c =>
      ((measurable_pi_apply c).comp ((measurable_pi_apply l).comp ((measurable_Cz M Θ).comp measurable_fst))).add
        ((measurable_pi_apply c).comp ((measurable_pi_apply l).comp measurable_snd))
  bdd := ⟨M.G, fun z H => by unfold phiK; rw [abs_of_nonneg (M.gbd _ _).1]; exact (M.gbd _ _).2⟩
  lip := by
    have hCm : Measurable fun z => fro2 (Cz M z Θ) :=
      Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun c _ =>
        ((measurable_pi_apply c).comp ((measurable_pi_apply l).comp (measurable_Cz M Θ))).pow_const 2
    have hC0 : ∀ z, 0 ≤ fro2 (Cz M z Θ) := fun z => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨2 * |M.Kc|, fun z => 1 + 2 * √(fro2 (Cz M z Θ)), by positivity, (hCm.sqrt.const_mul 2).const_add 1, ?_, fun z => by positivity, ?_⟩
    · refine (memLp_const 1).add (MemLp.const_mul ?_ 2)
      rw [memLp_two_iff_integrable_sq hCm.sqrt.aestronglyMeasurable]
      have h1 : ∀ z, √(fro2 (Cz M z Θ)) ^ 2 = ∑ l, ∑ c, Cz M z Θ l c ^ 2 := fun z => Real.sq_sqrt (hC0 z)
      simp_rw [h1]
      refine integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun c _ => MemLp.integrable_sq (f := fun z => Cz M z Θ l c) ?_
      have h2 : ∀ i : Fin M.s, MemLp (fun z : Fin M.L × Fin M.s → ℝ => (M.σ * z (l, i) + M.a l i) * Θ i c) 2 (gaussV 1) := fun i => by
        have h3 := (((memLp_coord (E := Fin M.L × Fin M.s) 1 (l, i)).const_mul M.σ).add (memLp_const (M.a l i))).const_mul (Θ i c)
        exact (congrArg (fun f => MemLp f 2 (gaussV (E := Fin M.L × Fin M.s) 1)) (funext fun z => mul_comm _ _)).mp h3
      exact memLp_finsetSum Finset.univ fun i _ => h2 i
    · intro z H H'
      have htri : ∀ H : Fin M.L → Fin M.k → ℝ, √(fro2 (Cz M z Θ + Matrix.of H)) ≤ 2 * √(fro2 (Cz M z Θ)) + 2 * √(nsq H) := fun H => by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h1 : fro2 (Cz M z Θ + Matrix.of H) ≤ 2 * fro2 (Cz M z Θ) + 2 * nsq H := by
          simp only [fro2, nsq, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun b _ => by
            simp only [Matrix.add_apply, Matrix.of_apply]; nlinarith [sq_nonneg (Cz M z Θ l b - H l b)]
        nlinarith [Real.sq_sqrt (hC0 z), Real.sq_sqrt (nsq_nonneg H), mul_nonneg (Real.sqrt_nonneg (fro2 (Cz M z Θ))) (Real.sqrt_nonneg (nsq H)), hC0 z, nsq_nonneg H]
      have hdiff : fro2 (Cz M z Θ + Matrix.of H - (Cz M z Θ + Matrix.of H')) = nsq (H - H') := by
        simp only [fro2, nsq, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Pi.sub_apply, add_sub_add_left_eq_sub]
      refine (M.glip _ _ _).trans ?_
      rw [hdiff]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have h1 := htri H
      have h2 := htri H'
      have h0 : 0 ≤ 1 + √(fro2 (Cz M z Θ + Matrix.of H)) + √(fro2 (Cz M z Θ + Matrix.of H')) := by positivity
      calc M.Kc * (1 + √(fro2 (Cz M z Θ + Matrix.of H)) + √(fro2 (Cz M z Θ + Matrix.of H')))
          ≤ |M.Kc| * (1 + √(fro2 (Cz M z Θ + Matrix.of H)) + √(fro2 (Cz M z Θ + Matrix.of H'))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |M.Kc| * (2 * (1 + 2 * √(fro2 (Cz M z Θ)) + √(nsq H) + √(nsq H'))) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = _ := by ring

lemma riskK_nonneg {n d : ℕ} (E : Matrix (Fin d) (Fin M.s) ℝ) (x : DataK M n d) (W : Matrix (Fin d) (Fin M.k) ℝ) : 0 ≤ riskK M E x W := by
  have h1 : 0 ≤ fro2 W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 := M.hlam
  have h3 : 0 ≤ ∑ μ, M.g (fieldsK M E W (x μ)) (tfieldsK M E (x μ)) := Finset.sum_nonneg fun _ _ => (M.gbd _ _).1
  unfold riskK; positivity

instance (n d : ℕ) : IsProbabilityMeasure (dataLawK M n d) := by
  change IsProbabilityMeasure (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin M.L => Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (M.σ ^ 2)))
  infer_instance

theorem ach_riskK {α : ℝ} {n d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (d j)) (Fin M.s) ℝ} (hS : GenSeq M α n d E)
    (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) {J : ℕ} {V : Fin J → (Fin M.L × Fin M.s → ℝ) × (Fin J → Fin M.L → ℝ) → Fin M.L → ℝ} {e : Fin J → ℝ}
    (hV : OrthoFam (gaussV (E := Fin M.L × Fin M.s) 1) V e) (C : Fin M.k → Fin J → ℝ) :
    ∀ ε > 0, ProbTo1 (fun j => dataLawK M (n j) (d j)) fun j => {x | minRiskK M (E j) x Set.univ ≤
      ∫ ω, M.g (Cz M ω.1 Θ + Matrix.of (idealF V (√α)⁻¹ C ω)) (HsK M ω.1) ∂sampLaw (gaussV (E := Fin M.L × Fin M.s) 1) M.L J +
        M.lam / (2 * α) * (fro2 Θ + (∑ b, ∑ j, C b j ^ 2) / M.σ ^ 2) + ε} := by
  intro ε hε
  choose E' hE1 hE2 hE3 using fun j => exists_compl (E j) (hS.orth j)
  obtain ⟨hn, hp, hρ⟩ := sizes_sub hS.hα hS.sizes M.s
  obtain ⟨ε', hε', hev⟩ := ridge_ev hS.hα M.hlam M.hσ hS.sizes (fro2 Θ) (∑ b, ∑ j, C b j ^ 2) hε
  have hach := ach_test hV hn hp hρ C (testFn_phiK M Θ) (φ' := fun _ => phiK M Θ) (D := fun _ _ => 0) (fun _ _ _ => by simp)
    (fun _ => integrable_const _) (fun _ => measurable_const) (fun _ _ => le_rfl) (by simp) ε' hε'
  refine probTo1_push (fun j => mp_data (L := M.L) (n := n j) M.σ (Equiv.refl _) (E j) (E' j) (hE1 j)) hach ?_
  filter_upwards [hev] with j hj y hy
  obtain ⟨R, hR1, hR2⟩ := hy
  have hd0 : (0 : ℝ) < d j := Nat.cast_pos.2 (hS.sizes.pos j).2
  have hsd : 0 < √(d j : ℝ) := Real.sqrt_pos.2 hd0
  have hσ := M.hσ
  let W : Matrix (Fin (d j)) (Fin M.k) ℝ := √(d j : ℝ) • (E j * Θ + (M.σ)⁻¹ • (E' j * Matrix.of R))
  set x : DataK M (n j) (d j) := fun μ l i => M.σ * (∑ a, y.1 μ ((Equiv.refl _).symm (l, a)) * E j i a + ∑ k, y.2 ((μ, l), k) * E' j i k) with hx
  -- the pieces
  have hxm : ∀ μ, x μ = M.σ • (Matrix.of (fun l a => y.1 μ (l, a)) * (E j)ᵀ + Matrix.of (fun l k => y.2 ((μ, l), k)) * (E' j)ᵀ) := fun μ => by
    ext l i; simp [hx, Matrix.mul_apply]
  have hE3' : (E' j)ᵀ * E j = 0 := by
    have := congrArg Matrix.transpose (hE3 j)
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  have hxE : ∀ μ, x μ * E j = M.σ • Matrix.of (fun l a => y.1 μ (l, a)) := fun μ => by
    rw [hxm, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hS.orth, hE3', Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hxE' : ∀ μ, x μ * E' j = M.σ • Matrix.of (fun l k => y.2 ((μ, l), k)) := fun μ => by
    rw [hxm, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hE2, hE3 j, Matrix.mul_one, Matrix.mul_zero, zero_add]
  have hEW : (E j)ᵀ * W = √(d j : ℝ) • Θ := by
    simp only [W]
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS.orth, hE3 j, Matrix.one_mul, Matrix.zero_mul, smul_zero, add_zero]
  have hf : ∀ μ, fieldsK M (E j) W (x μ) = Cz M (y.1 μ) Θ + Matrix.of (fun l b => ∑ k, y.2 ((μ, l), k) * R k b) := fun μ => by
    have h1 : x μ * W = √(d j : ℝ) • (M.σ • (Matrix.of (fun l a => y.1 μ (l, a)) * Θ) + Matrix.of (fun l k => y.2 ((μ, l), k)) * Matrix.of R) := by
      simp only [W]
      rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hxE, hxE', Matrix.smul_mul, Matrix.smul_mul, smul_smul,
        inv_mul_cancel₀ hσ.ne', one_smul]
    have h2 : Matrix.of (fun l c => ((E j *ᵥ M.a l) ᵥ* W) c) = √(d j : ℝ) • (Matrix.of (fun l i => M.a l i) * Θ) := by
      ext l c
      have h3 : (E j *ᵥ M.a l) ᵥ* W = M.a l ᵥ* ((E j)ᵀ * W) := by
        rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
      rw [Matrix.of_apply, h3, hEW, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
      simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [fieldsK, h1, h2, ← smul_add, smul_smul, inv_mul_cancel₀ hsd.ne', one_smul]
    ext l b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Cz, smul_eq_mul, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]
    ring
  have ht : ∀ μ, tfieldsK M (E j) (x μ) = HsK M (y.1 μ) := fun μ => by
    rw [tfieldsK, hxE]
    ext l b
    simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, HsK, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hW : fro2 W = d j * (fro2 Θ + (∑ k, ∑ b, R k b ^ 2) / M.σ ^ 2) := by
    have hfr : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ), fro2 A = (Aᵀ * A).trace := fun A => by
      simp only [fro2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => pow_two _
    have h1 : Wᵀ * W = (d j : ℝ) • (Θᵀ * Θ + (M.σ ^ 2)⁻¹ • ((Matrix.of R)ᵀ * Matrix.of R)) := by
      have h2 : ((E j * Θ + (M.σ)⁻¹ • (E' j * Matrix.of R))ᵀ * (E j * Θ + (M.σ)⁻¹ • (E' j * Matrix.of R))) =
          Θᵀ * Θ + (M.σ ^ 2)⁻¹ • ((Matrix.of R)ᵀ * Matrix.of R) := by
        rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        have a1 : Θᵀ * (E j)ᵀ * (E j * Θ) = Θᵀ * Θ := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E j)ᵀ, hS.orth, Matrix.one_mul]
        have a2 : Θᵀ * (E j)ᵀ * ((M.σ)⁻¹ • (E' j * Matrix.of R)) = 0 := by
          rw [Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (E j)ᵀ, hE3, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
        have a3 : ((M.σ)⁻¹ • ((Matrix.of R)ᵀ * (E' j)ᵀ)) * (E j * Θ) = 0 := by
          rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (E' j)ᵀ, hE3', Matrix.zero_mul, Matrix.mul_zero, smul_zero]
        have a4 : ((M.σ)⁻¹ • ((Matrix.of R)ᵀ * (E' j)ᵀ)) * ((M.σ)⁻¹ • (E' j * Matrix.of R)) = (M.σ ^ 2)⁻¹ • ((Matrix.of R)ᵀ * Matrix.of R) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (E' j)ᵀ, hE2, Matrix.one_mul, ← mul_inv, ← pow_two]
        rw [a1, a2, a3, a4]; simp
      simp only [W]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2, Real.mul_self_sqrt hd0.le]
    rw [hfr, h1, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, ← hfr, ← hfr]
    simp only [smul_eq_mul, fro2, Matrix.of_apply]
    ring
  have hval : riskK M (E j) x W = (n j : ℝ)⁻¹ * ∑ μ, phiK M Θ (y.1 μ) (fun l b => ∑ k, y.2 ((μ, l), k) * R k b) +
      (n j : ℝ)⁻¹ * (M.lam / 2 * (d j * (fro2 Θ + (∑ k, ∑ b, R k b ^ 2) / M.σ ^ 2))) := by
    rw [riskK, hW, mul_add]
    congr 2
    exact Finset.sum_congr rfl fun μ _ => by rw [hf, ht]; rfl
  have hmin : minRiskK M (E j) x Set.univ ≤ riskK M (E j) x W := csInf_le ⟨0, by
    rintro _ ⟨W', _, rfl⟩; exact riskK_nonneg M _ _ _⟩ ⟨W, Set.mem_univ _, rfl⟩
  refine hmin.trans ?_
  rw [hval]
  exact hj _ _ _ hR1 hR2

end Gen

end Explore

end GaussianComparison.Attention
