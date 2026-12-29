/-
Paper IV, `app:ampub`: the achievability theorem behind `prop:ampub`, `prop:ampubk`, `prop:linub` and `prop:linubk`.

**Status: proved.** Let `G` be an `nL × p` Gaussian matrix, independent of i.i.d. side information `z_1, …, z_n`,
`√(p/n) → β`. Let `V_1, …, V_J` be orthonormal (or zero) functions of `(z, g)`, `V_j` depending on `g_i`, `i < j`, only. For
every coefficient matrix `C` there is a weight `R` (`p × K`), with `|R|_F² → |C|²`, whose fields `(GR)_μ` are close in mean
square to the i.i.d. variables `Σ_j C_{bj}(β V_j(z_μ, g_μ) + g_{j,μ})` (`explore_ach`).
-/
import GaussianComparison.Attention.AchTools

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit

noncomputable section

namespace GaussianComparison.Attention

namespace Explore

variable {𝒵 : Type} [MeasurableSpace 𝒵] {L J : ℕ}

/-- The law of one sample: side information and `J` Gaussian vectors in `ℝ^L`. -/
abbrev sampLaw (ζ : Measure 𝒵) (L J : ℕ) : Measure (𝒵 × (Fin J → Fin L → ℝ)) :=
  ζ.prod (Measure.pi fun _ : Fin J => gaussV (E := Fin L) 1)

/-- Orthonormal (or zero) adapted functions. -/
structure OrthoFam (ζ : Measure 𝒵) (V : Fin J → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) (e : Fin J → ℝ) : Prop where
  meas : ∀ j, Measurable (V j)
  l2 : ∀ j l, MemLp (fun ω => V j ω l) 2 (sampLaw ζ L J)
  he : ∀ j, e j = 0 ∨ e j = 1
  hz : ∀ j, e j = 0 → ∀ ω, V j ω = 0
  gram : ∀ i j, ∫ ω, ∑ l, V i ω l * V j ω l ∂sampLaw ζ L J = if i = j then e i else 0
  adapted : ∀ j z g g', (∀ i < j, g i = g' i) → V j (z, g) = V j (z, g')

/-- The idealised field `Σ_j C_{bj}(β V_j + g_j)`. -/
def idealF (V : Fin J → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) (β : ℝ) {K : ℕ} (C : Fin K → Fin J → ℝ)
    (ω : 𝒵 × (Fin J → Fin L → ℝ)) : Fin L → Fin K → ℝ := fun l b => ∑ j, C b j * (β * V j ω l + ω.2 j l)

/-- The space of data and auxiliary variables, `N = n × L` rows and `p` columns. -/
abbrev Big (𝒵 : Type) (n L p J : ℕ) := (Fin n → 𝒵) × Aux (Fin n × Fin L) (Fin p) J

abbrev bigLaw (ζ : Measure 𝒵) (n L p J : ℕ) : Measure (Big 𝒵 n L p J) :=
  (Measure.pi fun _ : Fin n => ζ).prod (auxLaw (Fin n × Fin L) (Fin p) J)

/-- The variables of sample `μ`. -/
def samp {n p : ℕ} (x : Big 𝒵 n L p J) (μ : Fin n) : 𝒵 × (Fin J → Fin L → ℝ) := (x.1 μ, fun j l => x.2.2.1 j (μ, l))

lemma mp_samp (ζ : Measure 𝒵) [IsProbabilityMeasure ζ] (n p : ℕ) :
    MeasurePreserving (samp (L := L) (J := J)) (bigLaw ζ n L p J) (Measure.pi fun _ : Fin n => sampLaw ζ L J) := by
  -- `g : J × (n × L)` to `n → J → L`
  have h1 : MeasurePreserving (fun (g : Fin J → Fin n × Fin L → ℝ) (μ : Fin n) (j : Fin J) (l : Fin L) => g j (μ, l))
      (Measure.pi fun _ : Fin J => gaussV (E := Fin n × Fin L) 1)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin J => gaussV (E := Fin L) 1) := by
    have a1 := mp_transp (A := Fin J) (B := Fin n × Fin L)
    have a2 := (mp_uncurry (A := Fin n × Fin L) (B := Fin J)).comp a1
    have a3 := (mp_relabel (A := (Fin n × Fin L) × Fin J) (B := Fin n × (Fin J × Fin L))
      ⟨fun x => ((x.1, x.2.2), x.2.1), fun x => (x.1.1, (x.2, x.1.2)), fun _ => rfl, fun _ => rfl⟩).comp a2
    have a4 := (mp_curry (A := Fin n) (B := Fin J × Fin L)).comp a3
    exact (measurePreserving_pi (fun _ : Fin n => gaussV (E := Fin J × Fin L) 1) _ fun _ => mp_curry (A := Fin J) (B := Fin L)).comp a4
  have h2 : MeasurePreserving (fun x : Big 𝒵 n L p J => (x.1, x.2.2.1)) (bigLaw ζ n L p J)
      ((Measure.pi fun _ : Fin n => ζ).prod (Measure.pi fun _ : Fin J => gaussV (E := Fin n × Fin L) 1)) :=
    (MeasurePreserving.id _).prod (measurePreserving_fst.comp measurePreserving_snd)
  exact (measurePreserving_arrowProdEquivProdArrow 𝒵 (Fin J → Fin L → ℝ) (Fin n) (fun _ => ζ)
    (fun _ => Measure.pi fun _ : Fin J => gaussV (E := Fin L) 1)).symm.comp (((MeasurePreserving.id _).prod h1).comp h2)

lemma mp_hcol (ζ : Measure 𝒵) [IsProbabilityMeasure ζ] (n p : ℕ) :
    MeasurePreserving (fun (x : Big 𝒵 n L p J) (k : Fin p) (j : Fin J) => x.2.1 j k) (bigLaw ζ n L p J)
      (Measure.pi fun _ : Fin p => gaussV (E := Fin J) 1) :=
  (mp_transp (A := Fin J) (B := Fin p)).comp (measurePreserving_fst.comp measurePreserving_snd)

section Main

variable {ζ : Measure 𝒵} [IsProbabilityMeasure ζ] {V : Fin J → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ} {e : Fin J → ℝ}

lemma memLp_g (j : Fin J) (l : Fin L) : MemLp (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => ω.2 j l) 2 (sampLaw ζ L J) := by
  have h : MeasurePreserving (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => ω.2 j) (sampLaw ζ L J) (gaussV (E := Fin L) 1) :=
    (measurePreserving_eval (fun _ : Fin J => gaussV (E := Fin L) 1) j).comp measurePreserving_snd
  exact (memLp_coord (v := 1) l).comp_measurePreserving h

lemma integral_g_sq (j : Fin J) : ∫ ω, ∑ l, ω.2 j l * ω.2 j l ∂sampLaw ζ L J = (L : ℝ) := by
  have h : MeasurePreserving (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => ω.2 j) (sampLaw ζ L J) (gaussV (E := Fin L) 1) :=
    (measurePreserving_eval (fun _ : Fin J => gaussV (E := Fin L) 1) j).comp measurePreserving_snd
  rw [integral_finsetSum (f := fun l (ω : 𝒵 × (Fin J → Fin L → ℝ)) => ω.2 j l * ω.2 j l) _ fun l _ => ((memLp_g j l).integrable_mul (memLp_g j l))]
  have : ∀ l, ∫ ω : 𝒵 × (Fin J → Fin L → ℝ), ω.2 j l * ω.2 j l ∂sampLaw ζ L J = 1 := fun l => by
    have h1 : ∫ y : Fin L → ℝ, y l * y l ∂gaussV 1 = 1 := by
      rw [cov_coord]; simp
    rw [← h1, ← h.map_eq, integral_map h.measurable.aemeasurable]
    exact (((measurable_pi_apply l).mul (measurable_pi_apply l)).aestronglyMeasurable)
  simp [this]

/-- `V_i` is orthogonal to `g_j`, `j ≥ i`. -/
lemma integral_V_g (hV : OrthoFam ζ V e) {i j : Fin J} (hij : i ≤ j) :
    ∫ ω, ∑ l, V i ω l * ω.2 j l ∂sampLaw ζ L J = 0 := by
  -- flip the sign of `g_j`
  let f : 𝒵 × (Fin J → Fin L → ℝ) → 𝒵 × (Fin J → Fin L → ℝ) := fun ω => (ω.1, fun i => if i = j then -ω.2 i else ω.2 i)
  have hneg : MeasurePreserving (fun y : Fin L → ℝ => -y) (gaussV (E := Fin L) 1) (gaussV (E := Fin L) 1) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_neg, by rw [gaussianReal_map_neg]; simp⟩
  have hf : MeasurePreserving f (sampLaw ζ L J) (sampLaw ζ L J) := by
    refine (MeasurePreserving.id ζ).prod (measurePreserving_pi (f := fun i (y : Fin L → ℝ) => if i = j then -y else y) _ _ fun i => ?_)
    by_cases hi : i = j
    · simp only [hi, if_true]; exact hneg
    · simp only [hi, if_false]; exact MeasurePreserving.id _
  have hm : AEStronglyMeasurable (fun ω : 𝒵 × (Fin J → Fin L → ℝ) => ∑ l, V i ω l * ω.2 j l) (sampLaw ζ L J) :=
    (Finset.measurable_sum _ fun l _ => ((measurable_pi_apply l).comp (hV.meas i)).mul
      ((measurable_pi_apply l).comp ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
  have h1 : ∫ ω, ∑ l, V i ω l * ω.2 j l ∂sampLaw ζ L J = ∫ ω, ∑ l, V i (f ω) l * (f ω).2 j l ∂sampLaw ζ L J := by
    conv_lhs => rw [← hf.map_eq]
    rw [integral_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact hm)]
  have h2 : ∀ ω, ∑ l, V i (f ω) l * (f ω).2 j l = -∑ l, V i ω l * ω.2 j l := fun ω => by
    have : V i (f ω) = V i ω := hV.adapted i ω.1 _ _ fun i' hi' => by
      simp only [(hi'.trans_le hij).ne, if_false]
    rw [this, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp [f]
  simp_rw [h2, integral_neg] at h1
  linarith

/-- The explored vectors, normalised. -/
def aV (V : Fin J → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) {n : ℕ} (θ : Fin n → 𝒵) (g : Fin J → Fin n × Fin L → ℝ) (j : Fin J) :
    Fin n × Fin L → ℝ := fun x => (√(n : ℝ))⁻¹ * V j (θ x.1, fun i l => g i (x.1, l)) x.2

/-- The weight. -/
def Rw {p K : ℕ} (C : Fin K → Fin J → ℝ) (h : Fin J → Fin p → ℝ) (k : Fin p) (b : Fin K) : ℝ :=
  ∑ j, C b j * gs (fun j k => (√(p : ℝ))⁻¹ * h j k) j k

lemma adapted_aV (hV : OrthoFam ζ V e) (n p : ℕ) (θ : Fin n → 𝒵) :
    Adapted (ι := Fin n × Fin L) (κ := Fin p) J (fun j g => gs (aV V θ g) j)
      (fun j h => gs (fun j k => (√(p : ℝ))⁻¹ * h j k) j) where
  w1 j g := gs_self _ j
  u1 j h := gs_self _ j
  wo i j g h := gs_orth _ h
  uo i j g h := gs_orth _ h
  wa j g g' hg := gs_congr _ _ _ j rfl fun i hi => by
    funext x
    simp only [aV]
    rw [hV.adapted i (θ x.1) _ (fun i l => g' i (x.1, l)) fun i' hi' => by rw [hg i' (hi'.trans_le hi)]]
  ua j h h' hh := gs_congr _ _ _ j rfl fun i hi => by simp only [hh i hi]
  hu i j h hij := by
    have h1 := dot_gs_of_lt (fun j k => (√(p : ℝ))⁻¹ * h j k) hij
    by_cases hp : (√(p : ℝ))⁻¹ = 0
    · have h0 : gs (fun j k => (√(p : ℝ))⁻¹ * h j k) i = 0 := by
        have : gr (fun j k => (√(p : ℝ))⁻¹ * h j k) i = 0 := by
          simp only [gr, hp, zero_mul]
          have hz : ∀ v : Fin p → ℝ, (fun _ : Fin p => (0 : ℝ)) ⬝ᵥ v = 0 := fun v => by simp [dotProduct]
          simp only [hz, zero_smul, ite_self, Finset.sum_const_zero]
          funext k; simp
        rw [gs_eq, this, smul_zero]
      rw [h0, dotProduct_zero]
    · have h2 : (√(p : ℝ))⁻¹ * (h j ⬝ᵥ gs (fun j k => (√(p : ℝ))⁻¹ * h j k) i) = 0 := by
        rw [← h1]; simp only [dotProduct, Finset.mul_sum, mul_assoc]
      exact (mul_eq_zero.1 h2).resolve_left hp

/-- Statistics for the filter argument. -/
def stat (V : Fin J → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) {n p : ℕ} (x : Big 𝒵 n L p J) (i j : Fin J) : Fin 4 → ℝ :=
  ![(n : ℝ)⁻¹ * ∑ μ, ∑ l, V i (samp x μ) l * V j (samp x μ) l, (p : ℝ)⁻¹ * ∑ k, x.2.1 i k * x.2.1 j k,
    if i ≤ j then (n : ℝ)⁻¹ * ∑ μ, ∑ l, V i (samp x μ) l * (samp x μ).2 j l else 0,
    (n : ℝ)⁻¹ * ∑ μ, ∑ l, (samp x μ).2 j l * (samp x μ).2 j l]

/-- Their limits. -/
def statL (L : ℕ) (e : Fin J → ℝ) (i j : Fin J) : Fin 4 → ℝ :=
  ![if i = j then e i else 0, if i = j then 1 else 0, 0, L]

lemma convProb_const {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} (v : ℝ) :
    ConvProb μ (fun _ _ => v) v := fun η hη => by
  have : ∀ j, (μ j).real {ω : Ω j | η < |v - v|} = 0 := fun j => by
    have : {ω : Ω j | η < |v - v|} = ∅ := by ext; simp [hη.le]
    rw [this, measureReal_empty]
  exact tendsto_const_nhds.congr fun j => (this j).symm

lemma avg_conv {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (p : ℕ → ℕ) {f g : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ}
    (hfm : ∀ l, Measurable fun ω => f ω l) (hgm : ∀ l, Measurable fun ω => g ω l)
    (hf : ∀ l, MemLp (fun ω => f ω l) 2 (sampLaw ζ L J)) (hg : ∀ l, MemLp (fun ω => g ω l) 2 (sampLaw ζ L J)) :
    ConvProb (fun j => bigLaw ζ (n j) L (p j) J) (fun j x => (n j : ℝ)⁻¹ * ∑ μ, ∑ l, f (samp x μ) l * g (samp x μ) l)
      (∫ ω, ∑ l, f ω l * g ω l ∂sampLaw ζ L J) := by
  have h := lln_L1 (sampLaw ζ L J) hn (integrable_finsetSum Finset.univ fun l _ => (hf l).integrable_mul (hg l))
  refine ConvProb.comp_mp (Y := fun j (ω : Fin (n j) → 𝒵 × (Fin J → Fin L → ℝ)) => (n j : ℝ)⁻¹ * ∑ μ, ∑ l, f (ω μ) l * g (ω μ) l)
    (fun j => mp_samp ζ (n j) (p j)) (fun k => ?_) h
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ =>
    ((hfm l).comp (measurable_pi_apply i)).mul ((hgm l).comp (measurable_pi_apply i))).const_mul _

lemma stat_conv (hV : OrthoFam ζ V e) {n p : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (i j : Fin J) (t : Fin 4) : ConvProb (fun j => bigLaw ζ (n j) L (p j) J) (fun _ x => stat V x i j t) (statL L e i j t) := by
  have hVm : ∀ i l, Measurable fun ω => V i ω l := fun i l => (measurable_pi_apply l).comp (hV.meas i)
  have hgm : ∀ (i : Fin J) (l : Fin L), Measurable fun ω : 𝒵 × (Fin J → Fin L → ℝ) => ω.2 i l := fun i l => by fun_prop
  have h0 := avg_conv (ζ := ζ) hn p (hVm i) (hVm j) (hV.l2 i) (hV.l2 j)
  rw [hV.gram] at h0
  have h1 : ConvProb (fun j => bigLaw ζ (n j) L (p j) J) (fun q (x : Big 𝒵 (n q) L (p q) J) => (p q : ℝ)⁻¹ * ∑ k, x.2.1 i k * x.2.1 j k)
      (if i = j then 1 else 0) := by
    have h := lln_L1 (gaussV (E := Fin J) 1) hp (integrable_coord_mul (v := 1) i j)
    rw [cov_coord] at h
    refine ConvProb.comp_mp (Y := fun q (ω : Fin (p q) → Fin J → ℝ) => (p q : ℝ)⁻¹ * ∑ k, ω k i * ω k j)
      (fun j => mp_hcol (L := L) ζ (n j) (p j)) (fun k => by fun_prop) ?_
    simpa using h
  have h2 : ConvProb (fun j => bigLaw ζ (n j) L (p j) J) (fun q (x : Big 𝒵 (n q) L (p q) J) =>
      if i ≤ j then (n q : ℝ)⁻¹ * ∑ μ, ∑ l, V i (samp x μ) l * (samp x μ).2 j l else 0) 0 := by
    by_cases hij : i ≤ j
    · have h := avg_conv (ζ := ζ) hn p (hVm i) (hgm j) (hV.l2 i) (memLp_g (ζ := ζ) j)
      rw [integral_V_g hV hij] at h
      simpa only [hij, if_true] using h
    · simpa only [hij, if_false] using convProb_const 0
  have h3 := avg_conv (ζ := ζ) hn p (hgm j) (hgm j) (memLp_g (ζ := ζ) j) (memLp_g (ζ := ζ) j)
  rw [integral_g_sq] at h3
  match t with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3

lemma inv_sqrt_mul (n : ℕ) (a b : ℝ) : (√(n : ℝ))⁻¹ * a * ((√(n : ℝ))⁻¹ * b) = (n : ℝ)⁻¹ * (a * b) := by
  have : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [← this]; ring

lemma dot_norm_pair {n : ℕ} (f g : Fin n → Fin L → ℝ) :
    (fun x : Fin n × Fin L => (√(n : ℝ))⁻¹ * f x.1 x.2) ⬝ᵥ (fun x : Fin n × Fin L => (√(n : ℝ))⁻¹ * g x.1 x.2) =
      (n : ℝ)⁻¹ * ∑ μ, ∑ l, f μ l * g μ l := by
  simp only [dotProduct, Fintype.sum_prod_type, inv_sqrt_mul, Finset.mul_sum]

lemma measurable_aV (hV : OrthoFam ζ V e) (n : ℕ) :
    Measurable fun q : (Fin n → 𝒵) × (Fin J → Fin n × Fin L → ℝ) => aV V q.1 q.2 := by
  refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun x => ?_
  refine Measurable.const_mul ((measurable_pi_apply x.2).comp ((hV.meas j).comp ?_)) _
  fun_prop

set_option maxHeartbeats 1600000 in
theorem explore_ach (hV : OrthoFam ζ V e) {n p : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop) {β : ℝ}
    (hρ : Tendsto (fun j => √(p j : ℝ) / √(n j : ℝ)) atTop (𝓝 β)) {K : ℕ} (C : Fin K → Fin J → ℝ) :
    ∃ Φ : ∀ j, Big 𝒵 (n j) L (p j) J → ((Fin (n j) × Fin L) × Fin (p j) → ℝ),
      (∀ j, MeasurePreserving (fun x => (x.1, Φ j x)) (bigLaw ζ (n j) L (p j) J)
        ((Measure.pi fun _ : Fin (n j) => ζ).prod (gaussV (E := (Fin (n j) × Fin L) × Fin (p j)) 1))) ∧
      ConvProb (fun j => bigLaw ζ (n j) L (p j) J) (fun j x => (n j : ℝ)⁻¹ * ∑ μ, ∑ l, ∑ b,
        (∑ k, Φ j x ((μ, l), k) * Rw C x.2.1 k b - idealF V β C (samp x μ) l b) ^ 2) 0 ∧
      ConvProb (fun j => bigLaw ζ (n j) L (p j) J) (fun j x => ∑ k, ∑ b, Rw C x.2.1 k b ^ 2) (∑ b, ∑ j, C b j ^ 2) := by
  have hex := fun j => explore (ι := Fin (n j) × Fin L) (κ := Fin (p j)) J (Fin (n j) → 𝒵) (fun θ j g => gs (aV V θ g) j)
    (fun _ i h => gs (fun i k => (√(p j : ℝ))⁻¹ * h i k) i) (fun i => measurable_gs (measurable_aV hV (n j)) i.val i rfl)
    (fun i => measurable_gs (a := fun q : (Fin (n j) → 𝒵) × (Fin J → Fin (p j) → ℝ) => fun i k => (√(p j : ℝ))⁻¹ * q.2 i k)
      (by fun_prop) i.val i rfl) (fun θ => adapted_aV hV (n j) (p j) θ)
  choose Φ hΦm hΦp hΦ using hex
  refine ⟨fun j x => Φ j x.1 x.2, fun j => (MeasurePreserving.id (Measure.pi fun _ : Fin (n j) => ζ)).skew_product
    (g := fun θ a => Φ j θ a) (hΦm j) (ae_of_all _ fun θ => (hΦp j θ).map_eq), ?_⟩
  -- the filter
  let l : Filter (Σ j, Big 𝒵 (n j) L (p j) J) := comap (fun x => (x.1, fun i : (Fin J × Fin J) × Fin 4 => stat V x.2 i.1.1 i.1.2 i.2))
    (atTop ×ˢ 𝓝 fun i : (Fin J × Fin J) × Fin 4 => statL L e i.1.1 i.1.2 i.2)
  have hfst : Tendsto (fun x : Σ j, Big 𝒵 (n j) L (p j) J => x.1) l atTop := tendsto_fst.comp tendsto_comap
  have hst : ∀ i j t, Tendsto (fun x : Σ j, Big 𝒵 (n j) L (p j) J => stat V x.2 i j t) l (𝓝 (statL L e i j t)) := fun i j t =>
    (tendsto_pi_nhds.1 (tendsto_snd.comp (tendsto_comap (f := fun x : Σ j, Big 𝒵 (n j) L (p j) J =>
      (x.1, fun i : (Fin J × Fin J) × Fin 4 => stat V x.2 i.1.1 i.1.2 i.2))))) ((i, j), t)
  have hstat := fun i : (Fin J × Fin J) × Fin 4 => stat_conv hV hn hp i.1.1 i.1.2 i.2
  -- the normalised vectors
  let a : ∀ x : Σ j, Big 𝒵 (n j) L (p j) J, Fin J → Fin (n x.1) × Fin L → ℝ := fun x => aV V x.2.1 x.2.2.2.1
  let g' : ∀ x : Σ j, Big 𝒵 (n j) L (p j) J, Fin J → Fin (n x.1) × Fin L → ℝ := fun x j y => (√(n x.1 : ℝ))⁻¹ * x.2.2.2.1 j y
  let h' : ∀ x : Σ j, Big 𝒵 (n j) L (p j) J, Fin J → Fin (p x.1) → ℝ := fun x j k => (√(p x.1 : ℝ))⁻¹ * x.2.2.1 j k
  have hG : ∀ i j, Tendsto (fun x => a x i ⬝ᵥ a x j) l (𝓝 (if i = j then e i else 0)) := fun i j =>
    (hst i j 0).congr fun x => (dot_norm_pair (fun μ l => V i (samp x.2 μ) l) (fun μ l => V j (samp x.2 μ) l)).symm
  have hH : ∀ i j, Tendsto (fun x => h' x i ⬝ᵥ h' x j) l (𝓝 (if i = j then 1 else 0)) := fun i j =>
    (hst i j 1).congr fun x => by
      change (p x.1 : ℝ)⁻¹ * ∑ k, x.2.2.1 i k * x.2.2.1 j k = _
      simp only [h', dotProduct, inv_sqrt_mul, Finset.mul_sum]
  have hag : ∀ i j, i ≤ j → Tendsto (fun x => a x i ⬝ᵥ g' x j) l (𝓝 0) := fun i j hij =>
    (hst i j 2).congr fun x => by
      change (if i ≤ j then (n x.1 : ℝ)⁻¹ * ∑ μ, ∑ l, V i (samp x.2 μ) l * (samp x.2 μ).2 j l else 0) = _
      rw [if_pos hij]
      exact (dot_norm_pair (fun μ l => V i (samp x.2 μ) l) (fun μ l => (samp x.2 μ).2 j l)).symm
  have hgb : ∀ j, ∀ᶠ x in l, g' x j ⬝ᵥ g' x j ≤ (L : ℝ) + 1 := fun j => by
    have h1 : Tendsto (fun x => g' x j ⬝ᵥ g' x j) l (𝓝 (L : ℝ)) := (hst j j 3).congr fun x =>
      (dot_norm_pair (fun μ l => (samp x.2 μ).2 j l) (fun μ l => (samp x.2 μ).2 j l)).symm
    exact h1.eventually (ge_mem_nhds (by linarith))
  have hfield := fun b => field_tendsto (l := l) a g' h' hV.he (fun j hj x => by
    funext y; simp only [a, aV, hV.hz j hj]; simp) hG hH hag hgb (hρ.comp hfst) (C b)
  have hpos : ∀ᶠ x in l, 0 < n x.1 ∧ 0 < p x.1 := hfst.eventually ((hn.eventually_gt_atTop 0).and (hp.eventually_gt_atTop 0))
  refine ⟨convProb_of_filter hstat ?_, convProb_of_filter hstat ?_⟩
  · have hz := tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun b _ => (hfield b).1
    rw [Finset.sum_const_zero] at hz
    refine hz.congr' ?_
    filter_upwards [hpos] with x hx
    have hn0 : (0 : ℝ) < √(n x.1 : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hx.1)
    have hp0 : (0 : ℝ) < √(p x.1 : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hx.2)
    -- the entries
    have hent : ∀ (b : Fin K) (y : Fin (n x.1) × Fin L),
        (∑ j, C b j • ((((fun j => √(p j : ℝ) / √(n j : ℝ)) ∘ fun x : Σ j, Big 𝒵 (n j) L (p j) J => x.1) x * (h' x j ⬝ᵥ gs (h' x) j)) • gs (a x) j +
          (gs (h' x) j ⬝ᵥ gs (h' x) j) • (g' x j - ∑ i, if i ≤ j then (gs (a x) i ⬝ᵥ g' x j) • gs (a x) i else 0)) -
          ∑ j, C b j • (β • a x j + g' x j)) y =
        (√(n x.1 : ℝ))⁻¹ * (∑ k, Φ x.1 x.2.1 x.2.2 (y, k) * Rw C x.2.2.1 k b - idealF V β C (samp x.2 y.1) y.2 b) := fun b y => by
      have e1 : ∑ k, Φ x.1 x.2.1 x.2.2 (y, k) * Rw C x.2.2.1 k b =
          ∑ j, C b j * ∑ k, Φ x.1 x.2.1 x.2.2 (y, k) * gs (fun i k => (√(p x.1 : ℝ))⁻¹ * x.2.2.1 i k) j k := by
        simp only [Rw, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [e1, mul_sub, idealF, Finset.mul_sum, Finset.mul_sum, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hΦ x.1 x.2.1 x.2.2 j y]
        have e2 : h' x j ⬝ᵥ gs (h' x) j = (√(p x.1 : ℝ))⁻¹ * (x.2.2.1 j ⬝ᵥ gs (h' x) j) := by
          simp only [h', dotProduct, Finset.mul_sum, mul_assoc]
        have e3 : ∀ i, gs (a x) i ⬝ᵥ g' x j = (√(n x.1 : ℝ))⁻¹ * (gs (a x) i ⬝ᵥ x.2.2.2.1 j) := fun i => by
          simp only [g', dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have e4 : (∑ i, if i ≤ j then (gs (a x) i ⬝ᵥ g' x j) • gs (a x) i else 0) y =
            (√(n x.1 : ℝ))⁻¹ * ∑ i, if i ≤ j then (gs (a x) i ⬝ᵥ x.2.2.2.1 j) * gs (a x) i y else 0 := by
          rw [Finset.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs
          · rw [Pi.smul_apply, e3, smul_eq_mul, mul_assoc]
          · simp
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, e4, e2, Function.comp_apply]
        change C b j * (√(p x.1 : ℝ) / √(n x.1 : ℝ) * ((√(p x.1 : ℝ))⁻¹ * (x.2.2.1 j ⬝ᵥ gs (h' x) j)) * gs (a x) j y +
          (gs (h' x) j ⬝ᵥ gs (h' x) j) * ((√(n x.1 : ℝ))⁻¹ * x.2.2.2.1 j y - (√(n x.1 : ℝ))⁻¹ * ∑ i, if i ≤ j then (gs (a x) i ⬝ᵥ x.2.2.2.1 j) * gs (a x) i y else 0)) =
          (√(n x.1 : ℝ))⁻¹ * (C b j * ((x.2.2.1 j ⬝ᵥ gs (h' x) j) * gs (a x) j y +
            (gs (h' x) j ⬝ᵥ gs (h' x) j) * (x.2.2.2.1 j y - ∑ i, if i ≤ j then (gs (a x) i ⬝ᵥ x.2.2.2.1 j) * gs (a x) i y else 0)))
        have e5 : √(p x.1 : ℝ) / √(n x.1 : ℝ) * ((√(p x.1 : ℝ))⁻¹ * (x.2.2.1 j ⬝ᵥ gs (h' x) j)) =
            (√(n x.1 : ℝ))⁻¹ * (x.2.2.1 j ⬝ᵥ gs (h' x) j) := by field_simp
        rw [e5]; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, a, aV, g', samp]
        ring
    refine (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·) (hent b y) (hent b y)).trans ?_
    rw [Finset.sum_congr rfl fun b _ => Fintype.sum_prod_type _]
    simp only [inv_sqrt_mul, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => (pow_two _).symm
  · have h1 : Tendsto (fun x => ∑ b, ∑ j, C b j ^ 2 * (gs (h' x) j ⬝ᵥ gs (h' x) j)) l (𝓝 (∑ b, ∑ j, C b j ^ 2)) := by
      refine tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun j _ => ?_
      simpa using ((hfield b).2 j).const_mul (C b j ^ 2)
    refine h1.congr fun x => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (p x.1))))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e1 : ∀ k, Rw C x.2.2.1 k b ^ 2 = ∑ j, ∑ j', C b j * C b j' * (gs (h' x) j k * gs (h' x) j' k) := fun k => by
      rw [pow_two, Rw, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by
        change C b j * gs (h' x) j k * (C b j' * gs (h' x) j' k) = _; ring
    refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ => e1 k).symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · rw [← Finset.mul_sum, pow_two]; rfl
    · intro j' _ hj'
      rw [← Finset.mul_sum]
      have := gs_orth (h' x) (Ne.symm hj')
      rw [dotProduct] at this; rw [this, mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h

end Main

end Explore

end GaussianComparison.Attention
