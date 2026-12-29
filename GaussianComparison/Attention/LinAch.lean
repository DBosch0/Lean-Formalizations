/-
Paper IV, `app:linub`, `app:ubk`: the linear recursion behind the ridge bound.

**Status: proved.** The output map `s(P;z) = Δ(z) + bP` with `b² < γ = 1/(Lα)` has the state-evolution array
`K_{t,r} = q_{min(t,r)} Σ_Δ`, `q_{t+1} = (1 + b²q_t)/γ`, so `q_t → 1/(γ − b²)`. The fields after `T` steps are
`Δ(z) + N(0, w_T Σ_Δ)` with `w_T → (1+b)²/(γ − b²)` (`lin_ach`).
-/
import GaussianComparison.Attention.SELaw

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

noncomputable section

namespace GaussianComparison.Attention

namespace Explore

variable {𝒵 : Type} [MeasurableSpace 𝒵] {L J k : ℕ} {ζ : Measure 𝒵} [IsProbabilityMeasure ζ]

lemma sampLaw_fst : MeasurePreserving (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => ω.1) (sampLaw ζ L J) ζ := measurePreserving_fst

lemma mp_col (j : Fin J) : MeasurePreserving (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => ω.2 j) (sampLaw ζ L J) (gaussV (E := Fin L) 1) :=
  (measurePreserving_eval (fun _ : Fin J => gaussV (E := Fin L) 1) j).comp measurePreserving_snd

lemma int_gg (j j' : Fin J) (l : Fin L) : ∫ ω, ω.2 j l * ω.2 j' l ∂sampLaw ζ L J = if j = j' then 1 else 0 := by
  have h1 := (mp_transp (A := Fin J) (B := Fin L)).comp (measurePreserving_snd (μ := ζ) (ν := Measure.pi fun _ : Fin J => gaussV (E := Fin L) 1))
  have h2 : MeasurePreserving (fun (ω : 𝒵 × (Fin J → Fin L → ℝ)) (j : Fin J) => ω.2 j l) (sampLaw ζ L J) (gaussV (E := Fin J) 1) :=
    (measurePreserving_eval (fun _ : Fin L => gaussV (E := Fin J) 1) l).comp h1
  have h3 := integral_map (μ := sampLaw ζ L J) h2.measurable.aemeasurable (f := fun y : Fin J → ℝ => y j * y j')
    (by fun_prop : Measurable fun y : Fin J → ℝ => y j * y j').aestronglyMeasurable
  rw [h2.map_eq, cov_coord] at h3
  exact h3.symm

lemma int_g (j : Fin J) (l : Fin L) : ∫ ω, ω.2 j l ∂sampLaw ζ L J = 0 := by
  have hneg : MeasurePreserving (fun y : Fin L → ℝ => -y) (gaussV (E := Fin L) 1) (gaussV (E := Fin L) 1) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_neg, by rw [gaussianReal_map_neg]; simp⟩
  have h1 := integral_map (μ := sampLaw ζ L J) (mp_col (ζ := ζ) j).measurable.aemeasurable (f := fun y : Fin L → ℝ => y l) (measurable_pi_apply l).aestronglyMeasurable
  have h2 := integral_map (μ := gaussV (E := Fin L) 1) hneg.measurable.aemeasurable (f := fun y : Fin L → ℝ => y l) (measurable_pi_apply l).aestronglyMeasurable
  rw [(mp_col (ζ := ζ) j).map_eq] at h1
  rw [hneg.map_eq] at h2
  simp only [Pi.neg_apply, integral_neg] at h2
  rw [← h1]; linarith

lemma memLp_pf (D : Fin J → ℝ) (l : Fin L) : MemLp (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => ∑ j, D j * ω.2 j l) 2 (sampLaw ζ L J) :=
  memLp_finsetSum _ fun j _ => (memLp_g j l).const_mul _

lemma memLp_z {f : 𝒵 → ℝ} (hf : MemLp f 2 ζ) : MemLp (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => f ω.1) 2 (sampLaw ζ L J) :=
  hf.comp_measurePreserving sampLaw_fst

lemma int_zg {f : 𝒵 → ℝ} (hf : MemLp f 2 ζ) (D : Fin J → ℝ) (l : Fin L) : ∫ ω, f ω.1 * ∑ j, D j * ω.2 j l ∂sampLaw ζ L J = 0 := by
  have h : ∀ ω : 𝒵 × (Fin J → Fin L → ℝ), f ω.1 * ∑ j, D j * ω.2 j l = ∑ j, D j * (f ω.1 * ω.2 j l) := fun ω => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h]
  have hi : ∀ j, Integrable (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => D j * (f ω.1 * ω.2 j l)) (sampLaw ζ L J) := fun j =>
    ((memLp_z hf).integrable_mul (memLp_g j l)).const_mul _
  rw [integral_finsetSum _ fun j _ => hi j]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h2 : ∫ g : Fin J → Fin L → ℝ, g j l ∂(Measure.pi fun _ : Fin J => gaussV (E := Fin L) 1) = 0 := by
    have := int_g (ζ := ζ) (J := J) j l
    have h3 := integral_map (μ := sampLaw ζ L J) (measurePreserving_snd (μ := ζ) (ν := Measure.pi fun _ : Fin J => gaussV (E := Fin L) 1)).measurable.aemeasurable
      (f := fun g : Fin J → Fin L → ℝ => g j l) (by fun_prop : Measurable fun g : Fin J → Fin L → ℝ => g j l).aestronglyMeasurable
    rw [(measurePreserving_snd (μ := ζ) (ν := Measure.pi fun _ : Fin J => gaussV (E := Fin L) 1)).map_eq] at h3
    rw [h3]; exact this
  rw [integral_const_mul, integral_prod_mul (μ := ζ) (ν := Measure.pi fun _ : Fin J => gaussV (E := Fin L) 1) f (fun g => g j l), h2, mul_zero, mul_zero]

lemma int_pp (D D' : Fin J → ℝ) (l : Fin L) : ∫ ω, (∑ j, D j * ω.2 j l) * ∑ j, D' j * ω.2 j l ∂sampLaw ζ L J = ∑ j, D j * D' j := by
  have h : ∀ ω : 𝒵 × (Fin J → Fin L → ℝ), (∑ j, D j * ω.2 j l) * ∑ j, D' j * ω.2 j l = ∑ j, ∑ j', (D j * D' j') * (ω.2 j l * ω.2 j' l) := fun ω => by
    rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h]
  have hi : ∀ j j', Integrable (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => (D j * D' j') * (ω.2 j l * ω.2 j' l)) (sampLaw ζ L J) := fun j j' =>
    ((memLp_g j l).integrable_mul (memLp_g j' l)).const_mul _
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hi j j']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun j' _ => hi j j']
  simp_rw [integral_const_mul, int_gg]
  simp

lemma cov_lin {f f' : 𝒵 → ℝ} (hf : MemLp f 2 ζ) (hf' : MemLp f' 2 ζ) (β : ℝ) (D D' : Fin J → ℝ) (l : Fin L) :
    ∫ ω, (f ω.1 + β * ∑ j, D j * ω.2 j l) * (f' ω.1 + β * ∑ j, D' j * ω.2 j l) ∂sampLaw ζ L J = ∫ z, f z * f' z ∂ζ + β ^ 2 * ∑ j, D j * D' j := by
  have h : ∀ ω : 𝒵 × (Fin J → Fin L → ℝ), (f ω.1 + β * ∑ j, D j * ω.2 j l) * (f' ω.1 + β * ∑ j, D' j * ω.2 j l) =
      (f ω.1 * f' ω.1 + β ^ 2 * ((∑ j, D j * ω.2 j l) * ∑ j, D' j * ω.2 j l)) + (β * (f ω.1 * ∑ j, D' j * ω.2 j l) + β * (f' ω.1 * ∑ j, D j * ω.2 j l)) := fun ω => by ring
  simp_rw [h]
  have i1 : Integrable (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => f ω.1 * f' ω.1) (sampLaw ζ L J) := (memLp_z hf).integrable_mul (memLp_z hf')
  have i2 : Integrable (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => β ^ 2 * ((∑ j, D j * ω.2 j l) * ∑ j, D' j * ω.2 j l)) (sampLaw ζ L J) :=
    ((memLp_pf D l).integrable_mul (memLp_pf D' l)).const_mul _
  have i3 : Integrable (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => β * (f ω.1 * ∑ j, D' j * ω.2 j l)) (sampLaw ζ L J) := ((memLp_z hf).integrable_mul (memLp_pf D' l)).const_mul _
  have i4 : Integrable (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => β * (f' ω.1 * ∑ j, D j * ω.2 j l)) (sampLaw ζ L J) := ((memLp_z hf').integrable_mul (memLp_pf D l)).const_mul _
  have i12 : Integrable (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => f ω.1 * f' ω.1 + β ^ 2 * ((∑ j, D j * ω.2 j l) * ∑ j, D' j * ω.2 j l)) (sampLaw ζ L J) := i1.add i2
  have i34 : Integrable (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => β * (f ω.1 * ∑ j, D' j * ω.2 j l) + β * (f' ω.1 * ∑ j, D j * ω.2 j l)) (sampLaw ζ L J) := i3.add i4
  rw [integral_add i12 i34, integral_add i1 i2, integral_add i3 i4, integral_const_mul, integral_const_mul, integral_const_mul, int_zg hf, int_zg hf', int_pp]
  have e : ∫ ω : 𝒵 × (Fin J → Fin L → ℝ), f ω.1 * f' ω.1 ∂sampLaw ζ L J = ∫ z, f z * f' z ∂ζ := by
    have h3 := integral_map (μ := sampLaw ζ L J) (sampLaw_fst (ζ := ζ)).measurable.aemeasurable (f := fun z => f z * f' z)
      (by rw [(sampLaw_fst (ζ := ζ)).map_eq]; exact hf.aestronglyMeasurable.mul hf'.aestronglyMeasurable)
    rw [(sampLaw_fst (ζ := ζ)).map_eq] at h3; exact h3.symm
  rw [e]; ring

/-- `q_t`. -/
def qn (γ β : ℝ) (t : ℕ) : ℝ := (γ - β ^ 2)⁻¹ * (1 - (β ^ 2 / γ) ^ t)

lemma qn_succ {γ β : ℝ} (hγ : 0 < γ) (hβ : β ^ 2 < γ) (t : ℕ) : qn γ β (t + 1) = γ⁻¹ * (1 + β ^ 2 * qn γ β t) := by
  have h : γ - β ^ 2 ≠ 0 := by linarith
  unfold qn; rw [pow_succ (β ^ 2 / γ) t]
  generalize (β ^ 2 / γ) ^ t = x
  field_simp; ring

lemma qn_tendsto {γ β : ℝ} (hγ : 0 < γ) (hβ : β ^ 2 < γ) : Tendsto (qn γ β) atTop (𝓝 (γ - β ^ 2)⁻¹) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ β ^ 2 / γ by positivity) (by rwa [div_lt_one hγ])).const_sub 1
  have := h.const_mul (γ - β ^ 2)⁻¹
  rw [sub_zero, mul_one] at this; exact this

set_option maxHeartbeats 800000 in
/-- **The linear recursion.** `Sig` is `Σ_Δ`, and `R R^⊤ = ((1+β)²/(γ−β²)) Σ_Δ`. -/
theorem lin_ach (hL : 0 < L) {α : ℝ} (hα : 0 < α) {Δ : 𝒵 → Fin L → Fin k → ℝ} (hΔm : Measurable Δ) (hΔ2 : ∀ l b, MemLp (fun z => Δ z l b) 2 ζ)
    {Sig : Fin k → Fin k → ℝ} (hSig : ∀ b b', ∑ l, ∫ z, Δ z l b * Δ z l b' ∂ζ = L * Sig b b') {γ β : ℝ} (hγ : γ = 1 / (L * α)) (hβ : β ^ 2 < γ) (hβ1 : 1 + β ≠ 0)
    {R : Fin k → Fin k → ℝ} (hR : ∀ b b', ∑ j, R b j * R b' j = (1 + β) ^ 2 * (γ - β ^ 2)⁻¹ * Sig b b')
    {φ : 𝒵 × (Fin L → Fin k → ℝ) → ℝ} (hφm : Measurable φ) {G : ℝ} (hφb : ∀ q, |φ q| ≤ G) (hφc : ∀ z, Continuous fun P => φ (z, P)) :
    ∀ ε > 0, ∃ (J : ℕ) (V : Fin J → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) (e : Fin J → ℝ) (C : Fin k → Fin J → ℝ), OrthoFam ζ V e ∧
      ∫ ω, φ (ω.1, idealF V (√α)⁻¹ C ω) ∂sampLaw ζ L J ≤ ∫ ω, φ (ω.1, fun l b => Δ ω.1 l b + Pf R ω l b) ∂sampLaw ζ L k + ε ∧
      ∑ b, ∑ j, C b j ^ 2 ≤ (γ - β ^ 2)⁻¹ * ∑ b, Sig b b + ε := by
  intro ε hε
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hd : 0 < γ - β ^ 2 := by linarith
  have hαL : α * L = γ⁻¹ := by rw [hγ]; field_simp
  -- the variance after `T + 1` steps
  let w : ℕ → ℝ := fun T => β ^ 2 * qn γ β T + 2 * β * qn γ β T + qn γ β (T + 1)
  set wi := (1 + β) ^ 2 * (γ - β ^ 2)⁻¹ with hwi
  have hwi0 : 0 < wi := mul_pos (by positivity) (inv_pos.2 hd)
  have hw : Tendsto w atTop (𝓝 wi) := by
    have h1 := qn_tendsto hγ0 hβ
    have h2 := ((h1.const_mul (β ^ 2)).add (h1.const_mul (2 * β))).add (h1.comp (tendsto_add_atTop_nat 1))
    have e : β ^ 2 * (γ - β ^ 2)⁻¹ + 2 * β * (γ - β ^ 2)⁻¹ + (γ - β ^ 2)⁻¹ = wi := by rw [hwi]; ring
    rw [e] at h2; exact h2
  let ρ : ℕ → ℝ := fun T => √(w T / wi)
  have hρ : Tendsto ρ atTop (𝓝 1) := by
    have h := (hw.div_const wi).sqrt
    rw [div_self hwi0.ne', Real.sqrt_one] at h; exact h
  have hE : Tendsto (fun T => ∫ ω, φ (ω.1, fun l b => Δ ω.1 l b + ρ T * Pf R ω l b) ∂sampLaw ζ L k) atTop
      (𝓝 (∫ ω, φ (ω.1, fun l b => Δ ω.1 l b + Pf R ω l b) ∂sampLaw ζ L k)) := by
    have hm : ∀ T, Measurable fun ω : 𝒵 × (Fin k → Fin L → ℝ) => φ (ω.1, fun l b => Δ ω.1 l b + ρ T * Pf R ω l b) := fun T => by
      refine hφm.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b => ?_))
      exact ((measurable_pi_apply b).comp ((measurable_pi_apply l).comp (hΔm.comp measurable_fst))).add
        (((measurable_pi_apply b).comp ((measurable_pi_apply l).comp (measurable_Pf R))).const_mul _)
    refine tendsto_integral_of_dominated_convergence (fun _ => G) (fun T => (hm T).aestronglyMeasurable) (integrable_const _)
      (fun T => ae_of_all _ fun ω => hφb _) (ae_of_all _ fun ω => ?_)
    refine ((hφc ω.1).tendsto _).comp (tendsto_pi_nhds.2 fun l => tendsto_pi_nhds.2 fun b => ?_)
    have := (hρ.mul_const (Pf R ω l b)).const_add (Δ ω.1 l b)
    rwa [one_mul] at this
  have hC : Tendsto (fun T => qn γ β (T + 1) * ∑ b, Sig b b) atTop (𝓝 ((γ - β ^ 2)⁻¹ * ∑ b, Sig b b)) :=
    ((qn_tendsto hγ0 hβ).comp (tendsto_add_atTop_nat 1)).mul_const _
  obtain ⟨T, hT1, hT2, hT3⟩ := ((hE.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))).and ((hC.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))).and
    (hw.eventually (lt_mem_nhds hwi0)))).exists
  -- the recursion
  let s : ℕ → 𝒵 → (Fin L → Fin k → ℝ) → Fin L → Fin k → ℝ := fun _ z P l b => Δ z l b + β * P l b
  let a : ℕ → Fin k → Fin k → ℝ := fun _ c b => if c = b then 1 else 0
  have hsa : ∀ t z P l b, sa s a t z P l b = Δ z l b + β * P l b := fun t z P l b => by simp [sa, s, a]
  have hs : ∀ t < T + 1, Measurable fun q : 𝒵 × (Fin L → Fin k → ℝ) => s t q.1 q.2 := fun t _ =>
    measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b =>
      ((measurable_pi_apply b).comp ((measurable_pi_apply l).comp (hΔm.comp measurable_fst))).add (by fun_prop)
  obtain ⟨V, e, C, hV, hid, hK⟩ := se_core (ζ := ζ) (T := T + 1) (s := s) a hs (fun t D l b => by
    simp only [hsa]
    exact (memLp_z (hΔ2 l b)).add ((memLp_pf _ l).const_mul β)) hα
  have hrec : ∀ (t r : Fin (T + 1)) b b', ∑ j, Dc C t.succ b j * Dc C r.succ b' j = γ⁻¹ * (Sig b b' + β ^ 2 * ∑ j, Dc C t.castSucc b j * Dc C r.castSucc b' j) := fun t r b b' => by
    rw [hK]
    simp only [hsa, Pf]
    have hi : ∀ l, Integrable (fun ω : 𝒵 × (Fin ((T + 1) * k) → Fin L → ℝ) => (Δ ω.1 l b + β * ∑ j, Dc C t.castSucc b j * ω.2 j l) *
        (Δ ω.1 l b' + β * ∑ j, Dc C r.castSucc b' j * ω.2 j l)) (sampLaw ζ L ((T + 1) * k)) := fun l =>
      ((memLp_z (hΔ2 l b)).add ((memLp_pf _ l).const_mul β)).integrable_mul ((memLp_z (hΔ2 l b')).add ((memLp_pf _ l).const_mul β))
    rw [integral_finsetSum _ fun l _ => hi l, Finset.sum_congr rfl fun l _ => cov_lin (hΔ2 l b) (hΔ2 l b') β _ _ l, Finset.sum_add_distrib, hSig, ← hαL]
    simp; ring
  have hq0 : qn γ β 0 = 0 := by simp [qn]
  have hq : ∀ (t r : Fin (T + 1 + 1)) b b', ∑ j, Dc C t b j * Dc C r b' j = qn γ β (min t.val r.val) * Sig b b' := by
    intro t
    induction t using Fin.induction with
    | zero => intro r b b'; simp [Dc, hq0]
    | succ t ih =>
      intro r b b'
      refine Fin.cases ?_ (fun r => ?_) r
      · simp [Dc, hq0]
      · rw [hrec, ih, Fin.val_succ, Fin.val_succ, Nat.succ_min_succ, qn_succ hγ0 hβ]
        simp only [Fin.val_castSucc]; ring
  refine ⟨(T + 1) * k, V, e, fun b => C (ix (T + 1) k (Fin.last T, b)), hV, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hT1
    -- the fields
    let D : Fin k → Fin ((T + 1) * k) → ℝ := fun b j => β * Dc C (Fin.last T).castSucc b j + Dc C (Fin.last T).succ b j
    have hD : ∀ b b', ∑ j, D b j * D b' j = w T * Sig b b' := fun b b' => by
      have e1 : ∀ j, D b j * D b' j = β ^ 2 * (Dc C (Fin.last T).castSucc b j * Dc C (Fin.last T).castSucc b' j) + β * (Dc C (Fin.last T).castSucc b j * Dc C (Fin.last T).succ b' j) +
          β * (Dc C (Fin.last T).succ b j * Dc C (Fin.last T).castSucc b' j) + Dc C (Fin.last T).succ b j * Dc C (Fin.last T).succ b' j := fun j => by simp only [D]; ring
      rw [Finset.sum_congr rfl fun j _ => e1 j]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hq]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_succ, min_self, w]
      rw [min_eq_left (Nat.le_succ T), min_eq_right (Nat.le_succ T)]; ring
    let S : Matrix (Fin k) (Fin k) ℝ := Matrix.of D * (Matrix.of D)ᵀ
    have hS : S.PosSemidef := by
      have := Matrix.posSemidef_self_mul_conjTranspose (Matrix.of D)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hψ : Measurable fun q : 𝒵 × (Fin L → Fin k → ℝ) => φ (q.1, fun l b => Δ q.1 l b + q.2 l b) :=
      hφm.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b =>
        ((measurable_pi_apply b).comp ((measurable_pi_apply l).comp (hΔm.comp measurable_fst))).add (by fun_prop)))
    have hSe : ∀ b b', S b b' = ∑ j, D b j * D b' j := fun b b' => by simp [S, Matrix.mul_apply]
    have l1 := law_eq (L := L) ζ hS id D (fun i i' => hSe i i') hψ
    have l2 := law_eq (L := L) ζ hS id (fun b j => ρ T * R b j) (fun i i' => by
      have : ∑ j, ρ T * R i j * (ρ T * R i' j) = (ρ T * ρ T) * ∑ j, R i j * R i' j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hR, Real.mul_self_sqrt (div_nonneg hT3.le hwi0.le), id, id, hSe, hD, ← mul_assoc]
      congr 1; field_simp) hψ
    have h3 := l1.symm.trans l2
    have h4 : ∀ ω : 𝒵 × (Fin k → Fin L → ℝ), Pf (fun b j => ρ T * R b j) ω = fun l b => ρ T * Pf R ω l b := fun ω => by
      funext l b; simp only [Pf, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [h4] at h3
    rw [← h3]
    refine integral_congr_ae ?_
    filter_upwards [hid (Fin.last T)] with ω hω
    rw [hω]
    refine congrArg (fun P => φ (ω.1, P)) (funext fun l => funext fun b => ?_)
    rw [hsa]
    simp only [Pf, D, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc]
  · refine le_trans (le_of_eq ?_) hT2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hq (Fin.last T).succ (Fin.last T).succ b b
    simp only [Fin.val_succ, Fin.val_last, min_self] at this
    rw [← this]
    simp only [Dc, Fin.cases_succ, pow_two]

end Explore

end GaussianComparison.Attention
