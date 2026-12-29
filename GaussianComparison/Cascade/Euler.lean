/-
Paper V, `thm:upper_brouwer` (a), (b): Euler schemes for paths whose velocities follow an overlap.

The paper uses the path `A_l(t) = ℓ_l(state)` (or `B_l(t) = ρ_l(state)`), which is an ODE. Here the velocity is frozen on
each step of a grid of mesh `1/N` (an Euler scheme), and the error is controlled by uniform continuity of `ℓ`, `ρ` on a
compact set of states (`lem_cascade_iv`); then `N → ∞`.
-/
import GaussianComparison.Cascade.SkewTheta

open Finset Real MeasureTheory Matrix Filter Topology Uniformity
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### Uniform continuity on compact sets of states -/

/-- Closeness of two states in every coordinate. -/
def SClose (δ : ℝ) (x y : State k) : Prop :=
  |x.1 - y.1| ≤ δ ∧ (∀ l i j, |x.2.1 l i j - y.2.1 l i j| ≤ δ) ∧ ∀ l i j, |x.2.2 l i j - y.2.2 l i j| ≤ δ

lemma tendsto_unif_KM {F : Filter (State k × State k)} (hb : F.HasBasis (fun δ : ℝ => 0 < δ)
    fun δ => {p | SClose δ p.1 p.2}) (g : State k × State k → KM k × KM k)
    (hg : ∀ δ p, SClose δ p.1 p.2 → ∀ i j, |(g p).1 i j - (g p).2 i j| ≤ δ) : Tendsto g F (𝓤 (KM k)) := by
  refine (Metric.uniformity_basis_dist (α := KM k)).tendsto_right_iff.2 fun ε hε => hb.eventually_iff.2
    ⟨ε / 2, by positivity, fun p hp => ?_⟩
  show dist (g p).1 (g p).2 < ε
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((Matrix.norm_le_iff (by positivity : (0:ℝ) ≤ ε / 2)).2 fun i j => ?_) (by linarith)
  rw [Matrix.sub_apply, Real.norm_eq_abs]
  exact hg _ p hp i j

lemma state_unif {U : Set (State k × State k)} (hU : U ∈ 𝓤 (State k)) :
    ∃ δ > 0, ∀ x y : State k, SClose δ x y → (x, y) ∈ U := by
  set D : ℝ → Set (State k × State k) := fun δ => {p | SClose δ p.1 p.2}
  have hdir : DirectedOn (D ⁻¹'o (· ⊇ ·)) (Set.Ioi (0 : ℝ)) := fun a ha b hb => by
    refine ⟨min a b, (lt_min ha hb : 0 < min a b), ?_, ?_⟩
    · intro p hp
      exact ⟨hp.1.trans (min_le_left _ _), fun l i j => (hp.2.1 l i j).trans (min_le_left _ _),
        fun l i j => (hp.2.2 l i j).trans (min_le_left _ _)⟩
    · intro p hp
      exact ⟨hp.1.trans (min_le_right _ _), fun l i j => (hp.2.1 l i j).trans (min_le_right _ _),
        fun l i j => (hp.2.2 l i j).trans (min_le_right _ _)⟩
  have hb : (⨅ δ ∈ Set.Ioi (0 : ℝ), 𝓟 (D δ)).HasBasis (fun δ : ℝ => 0 < δ) D :=
    hasBasis_biInf_principal hdir ⟨1, (one_pos : (0:ℝ) < 1)⟩
  set F := ⨅ δ ∈ Set.Ioi (0 : ℝ), 𝓟 (D δ)
  have hle : F ≤ 𝓤 (State k) := by
    rw [← tendsto_id', uniformity_prod]
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_comap_iff.2 ?_⟩
    · refine (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff.2 fun ε hε => hb.eventually_iff.2
        ⟨ε / 2, by positivity, fun p hp => ?_⟩
      show dist p.1.1 p.2.1 < ε
      rw [Real.dist_eq]; linarith [hp.1]
    · rw [uniformity_prod]
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_comap_iff.2 ?_⟩
      · rw [Pi.uniformity]
        refine tendsto_iInf.2 fun l => tendsto_comap_iff.2 ?_
        exact tendsto_unif_KM hb _ fun δ p hp i j => hp.2.1 l i j
      · rw [Pi.uniformity]
        refine tendsto_iInf.2 fun l => tendsto_comap_iff.2 ?_
        exact tendsto_unif_KM hb _ fun δ p hp i j => hp.2.2 l i j
  obtain ⟨δ, hδ, hsub⟩ := hb.mem_iff.1 (hle hU)
  exact ⟨δ, hδ, fun x y h => hsub h⟩

/-- Uniform continuity on a compact set of states, in coordinates. -/
lemma unif_cont_state {f : State k → KM k} {C : Set (State k)} (hC : IsCompact C) (hf : ContinuousOn f C) {κ : ℝ}
    (hκ : 0 < κ) : ∃ δ > 0, ∀ x ∈ C, ∀ y ∈ C, SClose δ x y → ∀ i j, |f x i j - f y i j| ≤ κ := by
  have hu := hC.uniformContinuousOn_of_continuous hf
  have h1 := hu (Metric.dist_mem_uniformity hκ)
  rw [Filter.mem_map, mem_inf_principal] at h1
  obtain ⟨δ, hδ, hU⟩ := state_unif h1
  refine ⟨δ, hδ, fun x hx y hy hxy i j => ?_⟩
  have h2 : dist (f x) (f y) < κ := hU x y hxy ⟨hx, hy⟩
  rw [dist_eq_norm] at h2
  have h3 := Matrix.norm_apply_le_norm (f x - f y) (i := i) (j := j)
  rw [Matrix.sub_apply, Real.norm_eq_abs] at h3
  linarith

/-- A box of states. -/
def boxS (r : ℕ) (M : ℝ) : Set (State k) :=
  {s | IsState r s ∧ (∀ l i j, |s.2.1 l i j| ≤ M) ∧ ∀ l i j, |s.2.2 l i j| ≤ M}

lemma isClosed_monoT {f : State k → ℕ → KM k} (hf : ∀ l, Continuous fun s => f s l) :
    IsClosed {s | MonoT r (f s)} := by
  have e : {s | MonoT r (f s)} = {s | (f s 0).PosSemidef} ∩ ⋂ l ∈ Finset.range r, {s | (f s (l + 1) - f s l).PosSemidef} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
    exact ⟨fun h => ⟨h.zero, fun l hl => h.step l hl⟩, fun h => ⟨h.1, fun l hl => h.2 l hl⟩⟩
  rw [e]
  refine (isClosed_setOfPred_posSemidef.preimage (hf 0)).inter (isClosed_biInter fun l _ => ?_)
  exact isClosed_setOfPred_posSemidef.preimage ((hf (l + 1)).sub (hf l))

lemma isCompact_boxS (M : ℝ) : IsCompact (boxS (k := k) r M) := by
  set B : Set (KM k) := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-M) M
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ ((Set.univ.pi fun _ : ℕ => B) ×ˢ (Set.univ.pi fun _ : ℕ => B))) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ => hB).prod (isCompact_univ_pi fun _ => hB))
  refine hK.of_isClosed_subset ?_ ?_
  · have c1 : ∀ l i j, Continuous fun s : State k => s.2.1 l i j := fun l i j =>
      (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply l).comp (continuous_fst.comp continuous_snd)))
    have c2 : ∀ l i j, Continuous fun s : State k => s.2.2 l i j := fun l i j =>
      (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply l).comp (continuous_snd.comp continuous_snd)))
    have e : boxS (k := k) r M = ({s : State k | s.1 ∈ Set.Icc (0 : ℝ) 1} ∩ {s | MonoT r s.2.1} ∩ {s | MonoT r s.2.2}) ∩
        ((⋂ l, ⋂ i, ⋂ j, {s : State k | |s.2.1 l i j| ≤ M}) ∩ ⋂ l, ⋂ i, ⋂ j, {s : State k | |s.2.2 l i j| ≤ M}) := by
      ext s; simp only [boxS, IsState, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]; tauto
    rw [e]
    refine ((((isClosed_Icc.preimage continuous_fst).inter (isClosed_monoT fun l => (continuous_apply l).comp
      (continuous_fst.comp continuous_snd))).inter (isClosed_monoT fun l => (continuous_apply l).comp
      (continuous_snd.comp continuous_snd)))).inter ((isClosed_iInter fun l => isClosed_iInter fun i =>
      isClosed_iInter fun j => isClosed_le (c1 l i j).abs continuous_const).inter (isClosed_iInter fun l =>
      isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (c2 l i j).abs continuous_const))
  · rintro s ⟨hs, ha, hb⟩
    exact ⟨hs.1, fun l _ => fun i _ => fun j _ => abs_le.1 (ha l i j), fun l _ => fun i _ => fun j _ => abs_le.1 (hb l i j)⟩

/-! ### The Euler scheme -/

/-- `min(max(t − i/N, 0), 1/N)`: the time spent on step `i` before `t`. -/
def clampN (N i : ℕ) (t : ℝ) : ℝ := min (max (t - i / N) 0) (N : ℝ)⁻¹

lemma clampN_nonneg (N i : ℕ) (t : ℝ) : 0 ≤ clampN N i t :=
  le_min (le_max_right _ _) (inv_nonneg.2 (Nat.cast_nonneg _))

lemma clampN_lip (N i : ℕ) (s t : ℝ) : |clampN N i s - clampN N i t| ≤ |s - t| := by
  unfold clampN
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  ring_nf

section Floor

variable {N : ℕ} (hN : 0 < N) {t : ℝ}
include hN

lemma floor_div_le (ht : 0 ≤ t) : (⌊t * N⌋₊ : ℝ) / N ≤ t := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN']
  exact Nat.floor_le (mul_nonneg ht hN'.le)

lemma lt_floor_div : t < ((⌊t * N⌋₊ : ℝ) + 1) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [lt_div_iff₀ hN']
  exact Nat.lt_floor_add_one _

lemma floor_le_N (ht : 0 ≤ t) (ht1 : t ≤ 1) : ⌊t * N⌋₊ ≤ N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine Nat.floor_le_of_le ?_
  nlinarith

lemma clampN_lt (ht : 0 ≤ t) {i : ℕ} (hi : i < ⌊t * N⌋₊) : clampN N i t = (N : ℝ)⁻¹ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := floor_div_le hN ht
  have h2 : ((i : ℝ) + 1) / N ≤ (⌊t * N⌋₊ : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast hi) hN'.le
  have h3 : (N : ℝ)⁻¹ ≤ t - i / N := by
    have : ((i : ℝ) + 1) / N = i / N + (N : ℝ)⁻¹ := by field_simp
    linarith
  unfold clampN
  rw [max_eq_left (by have := inv_pos.2 hN'; linarith), min_eq_right h3]

lemma clampN_eq (ht : 0 ≤ t) : clampN N ⌊t * N⌋₊ t = t - (⌊t * N⌋₊ : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := floor_div_le hN ht
  have h2 := lt_floor_div hN (t := t)
  have h3 : t - (⌊t * N⌋₊ : ℝ) / N ≤ (N : ℝ)⁻¹ := by
    have : ((⌊t * N⌋₊ : ℝ) + 1) / N = (⌊t * N⌋₊ : ℝ) / N + (N : ℝ)⁻¹ := by field_simp
    linarith
  unfold clampN
  rw [max_eq_left (by linarith), min_eq_left h3]

lemma clampN_gt {i : ℕ} (hi : ⌊t * N⌋₊ < i) : clampN N i t = 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 := lt_floor_div hN (t := t)
  have h3 : ((⌊t * N⌋₊ : ℝ) + 1) / N ≤ i / N := div_le_div_of_nonneg_right (by exact_mod_cast hi) hN'.le
  unfold clampN
  rw [max_eq_right (by linarith), min_eq_left (inv_nonneg.2 hN'.le)]

/-- The sum of the steps up to `t`. -/
lemma sum_clampN {X : Type*} [AddCommGroup X] [Module ℝ X] (V : ℕ → X) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ i ∈ range N, clampN N i t • V i =
      ∑ i ∈ range ⌊t * N⌋₊, (N : ℝ)⁻¹ • V i + (t - (⌊t * N⌋₊ : ℝ) / N) • V ⌊t * N⌋₊ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hjN := floor_le_N hN ht ht1
  have hlt : ∀ i ∈ range ⌊t * N⌋₊, clampN N i t • V i = (N : ℝ)⁻¹ • V i := fun i hi => by
    rw [clampN_lt hN ht (Finset.mem_range.1 hi)]
  rcases hjN.lt_or_eq with h | h
  · rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt h), Finset.sum_range_succ, Finset.sum_congr rfl hlt,
      clampN_eq hN ht]
    rw [Finset.sum_eq_zero (s := Ico (⌊t * N⌋₊ + 1) N) fun i hi => by
      rw [clampN_gt hN (Finset.mem_Ico.1 hi).1, zero_smul]]
    rw [add_zero]
  · have e : t - (⌊t * N⌋₊ : ℝ) / N = 0 := by
      have := floor_div_le hN ht
      rw [h, div_self hN'.ne'] at this ⊢
      linarith
    rw [e, zero_smul, add_zero]
    rw [show range N = range ⌊t * N⌋₊ by rw [h], Finset.sum_congr rfl hlt]

lemma sum_clampN_one (ht : 0 ≤ t) (ht1 : t ≤ 1) : ∑ i ∈ range N, clampN N i t = t := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have := sum_clampN hN (fun _ => (1 : ℝ)) ht ht1
  simp only [smul_eq_mul, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  rw [this]; field_simp; ring

end Floor

/-- Hypotheses on a velocity field: monotone tuples with bounded entries at every state. -/
structure VelOK (r : ℕ) (V : State k → ℕ → KM k) (M : ℝ) : Prop where
  mono : ∀ s, IsState r s → MonoT r (V s)
  bd : ∀ s, IsState r s → ∀ l i j, |V s l i j| ≤ M

section Scheme

variable (VA VB : State k → ℕ → KM k) (e : ℕ → KM k) (N : ℕ)

/-- The nodes of the Euler scheme. -/
def eNode : ℕ → (ℕ → KM k) × (ℕ → KM k)
  | 0 => (e, 0)
  | j + 1 => ((eNode j).1 + (N : ℝ)⁻¹ • VA ((j : ℝ) / N, (eNode j).1, (eNode j).2),
      (eNode j).2 + (N : ℝ)⁻¹ • VB ((j : ℝ) / N, (eNode j).1, (eNode j).2))

/-- The state at node `j`. -/
def eSt (j : ℕ) : State k := ((j : ℝ) / N, (eNode VA VB e N j).1, (eNode VA VB e N j).2)

/-- The frozen velocities. -/
def eVA (j : ℕ) : ℕ → KM k := VA (eSt VA VB e N j)
def eVB (j : ℕ) : ℕ → KM k := VB (eSt VA VB e N j)

/-- The piecewise linear path. -/
def ePath (t : ℝ) : State k :=
  (t, e + ∑ i ∈ range N, clampN N i t • eVA VA VB e N i, ∑ i ∈ range N, clampN N i t • eVB VA VB e N i)

/-- The velocities along the path. -/
def eA (t : ℝ) : ℕ → KM k := eVA VA VB e N ⌊t * N⌋₊
def eB (t : ℝ) : ℕ → KM k := eVB VA VB e N ⌊t * N⌋₊

lemma eNode_eq (j : ℕ) : eNode VA VB e N j =
    (e + ∑ i ∈ range j, (N : ℝ)⁻¹ • eVA VA VB e N i, ∑ i ∈ range j, (N : ℝ)⁻¹ • eVB VA VB e N i) := by
  induction j with
  | zero => simp [eNode]
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc]
    show ((eNode VA VB e N j).1 + (N : ℝ)⁻¹ • VA (eSt VA VB e N j),
      (eNode VA VB e N j).2 + (N : ℝ)⁻¹ • VB (eSt VA VB e N j)) = _
    rw [ih]; rfl

/-- The path at `t ∈ [0,1]` is the node `⌊tN⌋` plus the frozen velocity times the time since the node. -/
lemma ePath_eq (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (ePath VA VB e N t).2.1 = (eSt VA VB e N ⌊t * N⌋₊).2.1 + (t - (⌊t * N⌋₊ : ℝ) / N) • eA VA VB e N t ∧
    (ePath VA VB e N t).2.2 = (eSt VA VB e N ⌊t * N⌋₊).2.2 + (t - (⌊t * N⌋₊ : ℝ) / N) • eB VA VB e N t := by
  simp only [ePath, eSt, eNode_eq, eA, eB]
  rw [sum_clampN hN _ ht ht1, sum_clampN hN _ ht ht1, add_assoc]
  exact ⟨rfl, rfl⟩

lemma hasDerivAt_clampN (hN : 0 < N) {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ m : ℕ, t ≠ m / N) (i : ℕ) :
    HasDerivAt (clampN N i) (if i = ⌊t * N⌋₊ then 1 else 0) t := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (⌊t * N⌋₊ : ℝ) / N < t := lt_of_le_of_ne (floor_div_le hN ht0) (ht _).symm
  have h2 := lt_floor_div hN (t := t)
  rcases lt_trichotomy i ⌊t * N⌋₊ with hi | hi | hi
  · rw [if_neg hi.ne]
    have h3 : ((i : ℝ) + 1) / N < t := lt_of_le_of_lt
      (div_le_div_of_nonneg_right (by exact_mod_cast hi) hN'.le) h1
    refine (hasDerivAt_const t ((N : ℝ)⁻¹)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h3] with s hs
    have : (N : ℝ)⁻¹ ≤ s - i / N := by
      have : ((i : ℝ) + 1) / N = i / N + (N : ℝ)⁻¹ := by field_simp
      have := Set.mem_Ioi.1 hs; linarith
    unfold clampN
    rw [max_eq_left (by have := inv_pos.2 hN'; linarith), min_eq_right this]
  · subst hi
    rw [if_pos rfl]
    refine ((hasDerivAt_id t).sub_const ((⌊t * N⌋₊ : ℝ) / N)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with s hs
    have : s - (⌊t * N⌋₊ : ℝ) / N ≤ (N : ℝ)⁻¹ := by
      have : ((⌊t * N⌋₊ : ℝ) + 1) / N = (⌊t * N⌋₊ : ℝ) / N + (N : ℝ)⁻¹ := by field_simp
      linarith [hs.2]
    unfold clampN
    rw [max_eq_left (by linarith [hs.1]), min_eq_left this]; rfl
  · rw [if_neg hi.ne']
    have h3 : t < (i : ℝ) / N := lt_of_lt_of_le h2
      (div_le_div_of_nonneg_right (by exact_mod_cast hi) hN'.le)
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h3] with s hs
    unfold clampN
    rw [max_eq_right (by linarith [Set.mem_Iio.1 hs]), min_eq_left (inv_nonneg.2 hN'.le)]

end Scheme

lemma monoT_zero : MonoT r (0 : ℕ → KM k) :=
  ⟨Matrix.PosSemidef.zero, fun l _ => by simpa using Matrix.PosSemidef.zero⟩

lemma monoT_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → KM k} (h : ∀ i ∈ s, MonoT r (f i)) :
    MonoT r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (monoT_zero : MonoT r (0 : ℕ → KM k))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section SchemeState

variable {VA VB : State k → ℕ → KM k} {e : ℕ → KM k} {N : ℕ} {MA MB Me : ℝ}

lemma eSt_state (hN : 0 < N) (hVA : VelOK r VA MA) (hVB : VelOK r VB MB) (he : MonoT r e) {j : ℕ} (hj : j ≤ N) :
    IsState r (eSt VA VB e N j) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  induction j with
  | zero => exact ⟨⟨by simp [eSt], by simp [eSt]⟩, he, monoT_zero⟩
  | succ j ih =>
    have hs := ih (by omega)
    refine ⟨⟨by simp only [eSt]; positivity, ?_⟩, ?_, ?_⟩
    · simp only [eSt]; rw [div_le_one hN']; exact_mod_cast hj
    · exact hs.2.1.add ((hVA.mono _ hs).smul (inv_nonneg.2 hN'.le))
    · exact hs.2.2.add ((hVB.mono _ hs).smul (inv_nonneg.2 hN'.le))

lemma ePath_state (hN : 0 < N) (hVA : VelOK r VA MA) (hVB : VelOK r VB MB) (he : MonoT r e) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsState r (ePath VA VB e N t) := by
  refine ⟨ht, he.add (monoT_sum _ fun i hi => ?_), (monoT_sum _ fun i hi => ?_ : MonoT r (∑ i ∈ range N, _))⟩
  · exact (hVA.mono _ (eSt_state hN hVA hVB he (Finset.mem_range.1 hi).le)).smul (clampN_nonneg _ _ _)
  · exact (hVB.mono _ (eSt_state hN hVA hVB he (Finset.mem_range.1 hi).le)).smul (clampN_nonneg _ _ _)

lemma sum_clamp_entry_le (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {V : ℕ → ℕ → KM k} {M : ℝ}
    (hV : ∀ i < N, ∀ l a b, |V i l a b| ≤ M) (l : ℕ) (a b : Fin k) :
    |(∑ i ∈ range N, clampN N i t • V i) l a b| ≤ M := by
  have e1 : (∑ i ∈ range N, clampN N i t • V i) l a b = ∑ i ∈ range N, clampN N i t * V i l a b := by
    simp [Finset.sum_apply, Matrix.sum_apply]
  rw [e1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ range N, |clampN N i t * V i l a b| ≤ ∑ i ∈ range N, clampN N i t * M :=
        Finset.sum_le_sum fun i hi => by
          rw [abs_mul, abs_of_nonneg (clampN_nonneg _ _ _)]
          exact mul_le_mul_of_nonneg_left (hV i (Finset.mem_range.1 hi) l a b) (clampN_nonneg _ _ _)
    _ = t * M := by rw [← Finset.sum_mul, sum_clampN_one hN ht.1 ht.2]
    _ ≤ M := by
      have hM : 0 ≤ M := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; exact a.elim0
        · exact (abs_nonneg _).trans (hV 0 hN l a b)
      nlinarith [ht.1, ht.2]

lemma entry_clamp (c : ℕ → KM k) (V : ℕ → ℕ → KM k) (t : ℝ) (l : ℕ) (a b : Fin k) :
    (c + ∑ i ∈ range N, clampN N i t • V i) l a b = c l a b + ∑ i ∈ range N, clampN N i t * V i l a b := by
  simp [Finset.sum_apply, Matrix.sum_apply]

/-- A piecewise linear path is a Lipschitz path whose derivative is the frozen velocity. -/
lemma lipPath_clamp (hN : 0 < N) (c : ℕ → KM k) (V : ℕ → ℕ → KM k) {M : ℝ} (hV : ∀ i < N, ∀ l a b, |V i l a b| ≤ M)
    (hmono : ∀ t ∈ Set.Icc (0 : ℝ) 1, MonoT r (c + ∑ i ∈ range N, clampN N i t • V i)) :
    LipPath r (fun t => c + ∑ i ∈ range N, clampN N i t • V i) (fun t => V ⌊t * N⌋₊) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨⟨N * M, fun s hs t ht l hl a b => ?_⟩, ?_, hmono⟩
  · rw [entry_clamp, entry_clamp, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range N, |clampN N i s * V i l a b - clampN N i t * V i l a b| ≤ ∑ i ∈ range N, M * |s - t| :=
          Finset.sum_le_sum fun i hi => by
            rw [← sub_mul, abs_mul, mul_comm]
            exact mul_le_mul (hV i (Finset.mem_range.1 hi) l a b) (clampN_lip N i s t) (abs_nonneg _)
              ((abs_nonneg _).trans (hV i (Finset.mem_range.1 hi) l a b))
      _ = N * M * |s - t| := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · have h0 : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), t ∉ Set.range fun m : ℕ => (m : ℝ) / N :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 ((Set.countable_range _).measure_zero volume))
    filter_upwards [h0, ae_restrict_mem measurableSet_Icc] with t h1 h2 l hl a b
    have ht : ∀ m : ℕ, t ≠ m / N := fun m hm => h1 ⟨m, hm.symm⟩
    have ht1 : t < 1 := lt_of_le_of_ne h2.2 (by have := ht N; rwa [div_self hN'.ne'] at this)
    have hj : ⌊t * N⌋₊ ∈ range N := by
      refine Finset.mem_range.2 ((Nat.floor_lt (mul_nonneg h2.1 hN'.le)).2 ?_)
      nlinarith
    have e1 : (fun s => (c + ∑ i ∈ range N, clampN N i s • V i) l a b) =
        fun s => c l a b + ∑ i ∈ range N, clampN N i s * V i l a b := funext fun s => entry_clamp c V s l a b
    rw [e1]
    have := (HasDerivAt.sum (u := range N) fun i _ =>
      (hasDerivAt_clampN N hN h2.1 ht i).mul_const (V i l a b)).const_add (c l a b)
    convert this using 1
    · ext s; simp
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hj, if_true]

end SchemeState

lemma floor_eq_of_mem {N j : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Ioo ((j : ℝ) / N) (((j : ℝ) + 1) / N)) :
    ⌊t * N⌋₊ = j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := ht.1; have h2 := ht.2
  rw [div_lt_iff₀ hN'] at h1; rw [lt_div_iff₀ hN'] at h2
  rw [Nat.floor_eq_iff (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; nlinarith)]
  exact ⟨h1.le, h2⟩

/-- The integral of a step function on the grid of mesh `1/N`. -/
lemma integral_step {N : ℕ} (hN : 0 < N) (G : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..1, G ⌊t * N⌋₊ = (N : ℝ)⁻¹ * ∑ j ∈ range N, G j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set a : ℕ → ℝ := fun j => (j : ℝ) / N
  have hle : ∀ j : ℕ, a j ≤ a (j + 1) := fun j => by
    simp only [a]; push_cast; exact div_le_div_of_nonneg_right (by linarith) hN'.le
  have hEq : ∀ j : ℕ, Set.EqOn (fun t : ℝ => G ⌊t * N⌋₊) (fun _ => G j) (Set.uIoo (a j) (a (j + 1))) := fun j t ht => by
    rw [Set.uIoo_of_le (hle j)] at ht
    simp only [a] at ht; push_cast at ht
    simp only [floor_eq_of_mem hN ht]
  have hint : ∀ j < N, IntervalIntegrable (fun t : ℝ => G ⌊t * N⌋₊) volume (a j) (a (j + 1)) := fun j _ =>
    (intervalIntegrable_const (c := G j)).congr_uIoo (hEq j).symm
  have hpiece : ∀ j : ℕ, ∫ t in (a j)..(a (j + 1)), G ⌊t * N⌋₊ = (N : ℝ)⁻¹ * G j := fun j => by
    have hs : ∀ᵐ t ∂volume, t ≠ a (j + 1) := by
      have := (Set.countable_singleton (a (j + 1))).measure_zero volume
      exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun t ht => by simpa using ht
    rw [intervalIntegral.integral_congr_ae (g := fun _ => G j) ?_, intervalIntegral.integral_const, smul_eq_mul]
    · simp only [a]; push_cast; field_simp; ring
    · filter_upwards [hs] with t ht htm
      rw [Set.uIoc_of_le (hle j)] at htm
      exact hEq j (by rw [Set.uIoo_of_le (hle j)]; exact ⟨htm.1, lt_of_le_of_ne htm.2 ht⟩)
  have := intervalIntegral.sum_integral_adjacent_intervals hint
  simp only [hpiece] at this
  rw [← Finset.mul_sum] at this
  have e0 : a 0 = 0 := by simp [a]
  have e1 : a N = 1 := by simp [a, div_self hN'.ne']
  rw [e0, e1] at this
  exact this.symm

/-! ### Truncation and bounds -/

/-- The tuple `a`, set to `0` beyond `r`. -/
def trunc (r : ℕ) (a : ℕ → KM k) : ℕ → KM k := fun l => if l ≤ r then a l else 0

lemma trunc_le {a : ℕ → KM k} {l : ℕ} (hl : l ≤ r) : trunc r a l = a l := if_pos hl
lemma trunc_gt {a : ℕ → KM k} {l : ℕ} (hl : r < l) : trunc r a l = 0 := if_neg (by omega)

lemma prevM_congr {a a' : ℕ → KM k} (h : ∀ l ≤ r, a l = a' l) {l : ℕ} (hl : l ≤ r) : prevM a l = prevM a' l := by
  unfold prevM; split_ifs with h0
  · rfl
  · exact h _ (by omega)

lemma gF_congr {a a' : ℕ → KM k} (h : ∀ l ≤ r, a l = a' l) : gF (n := n) (p := p) (r := r) a = gF a' := by
  funext ω
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h l (Nat.lt_succ_iff.1 l.2), prevM_congr h (Nat.lt_succ_iff.1 l.2)]

lemma hF_congr {b b' : ℕ → KM k} (h : ∀ l ≤ r, b l = b' l) : hF (n := n) (p := p) (r := r) b = hF b' := by
  funext ω
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h l (Nat.lt_succ_iff.1 l.2), prevM_congr h (Nat.lt_succ_iff.1 l.2)]

lemma Sys.F_congr (S : Sys n p k) {t : ℝ} {a a' b b' : ℕ → KM k} (ha : ∀ l ≤ r, a l = a' l) (hb : ∀ l ≤ r, b l = b' l) :
    S.F r (t, a, b) = S.F r (t, a', b') := by
  have : S.H (r := r) (t, a, b) = S.H (t, a', b') := by
    funext ω R
    simp only [Sys.H, Yst, gF_congr ha, hF_congr hb]
  unfold Sys.F; rw [this]

lemma Bfun_congr (lam : ℝ) (QR : KM k) {A A' B B' : ℕ → KM k} (ha : ∀ l ≤ r, A l = A' l) (hb : ∀ l ≤ r, B l = B' l) :
    Bfun lam r QR A B = Bfun lam r QR A' B' := by
  unfold Bfun
  rw [ha r le_rfl, Finset.sum_congr rfl fun l hl => by
    rw [ha l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)), hb l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]]

lemma monoT_trunc {a : ℕ → KM k} (h : MonoT r a) : MonoT r (trunc r a) :=
  ⟨by rw [trunc_le (Nat.zero_le _)]; exact h.zero, fun l hl => by
    rw [trunc_le hl.le, trunc_le hl]; exact h.step l hl⟩

lemma entry_le_trace {A Q : KM k} (hA : A.PosSemidef) (hQA : (Q - A).PosSemidef) (i j : Fin k) :
    |A i j| ≤ trace Q := by
  have hQ : Q.PosSemidef := by simpa using hQA.add hA
  have h1 := frob_le_trace hQA (by simpa using hQ.add hA)
  have := abs_entry_le h1 i j
  rwa [Real.sqrt_sq hQ.trace_nonneg] at this

/-- Entries of a tuple in `𝒦_A`, truncated. -/
lemma KA_entry {QL : KM k} {A : ℕ → KM k} (hA : A ∈ KA r QL) (l : ℕ) (i j : Fin k) :
    |trunc r A l i j| ≤ trace QL := by
  have hQL : QL.PosSemidef := by simpa using hA.2.add (hA.1.psd r le_rfl)
  by_cases hl : l ≤ r
  · rw [trunc_le hl]
    refine entry_le_trace (hA.1.psd l hl) ?_ i j
    have := hA.2.add (hA.1.le_last hl)
    convert this using 1; abel
  · rw [trunc_gt (by omega)]; simpa using hQL.trace_nonneg

lemma KB_entry {QR : KM k} {B : ℕ → KM k} (hB : B ∈ KB r QR) (l : ℕ) (i j : Fin k) :
    |trunc r B l i j| ≤ trace QR := by
  refine KA_entry ⟨hB.1, ?_⟩ l i j
  rw [hB.2, sub_self]; exact Matrix.PosSemidef.zero

/-- `𝖳` is bounded on `𝒦_A × 𝒦_B`. -/
lemma Sys.Good.T_bdd {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) :
    ∃ C, ∀ A ∈ KA r QL, ∀ B ∈ KB r QR, |S.T r A B| ≤ C := by
  set M := trace QL + trace QR
  have hK := isCompact_boxS (k := k) (r := r) M
  have hc : ContinuousOn (fun s => S.CC r s) (boxS r M) := fun s hs =>
    h.casc_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x hx => hx.1)
      hs.1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨|(S.lam * n)⁻¹| * C, fun A hA B hB => ?_⟩
  have hs : ((1 : ℝ), trunc r A, trunc r B) ∈ boxS (k := k) r M := by
    refine ⟨⟨⟨zero_le_one, le_rfl⟩, monoT_trunc hA.1, monoT_trunc hB.1⟩, fun l i j => ?_, fun l i j => ?_⟩
    · exact (KA_entry hA l i j).trans (le_add_of_nonneg_right (h.hQR.trace_nonneg))
    · exact (KB_entry hB l i j).trans (le_add_of_nonneg_left (h.hQL.trace_nonneg))
  have e : S.T r A B = -(S.lam * n)⁻¹ * S.CC r (1, trunc r A, trunc r B) := by
    rw [Sys.T, S.F_congr (r := r) (a' := trunc r A) (b' := trunc r B) (fun l hl => (trunc_le hl).symm)
      (fun l hl => (trunc_le hl).symm)]
    rfl
  rw [e, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (by simpa using hC _ hs) (abs_nonneg _)

/-! ### The sum rule along the Euler scheme -/

section SumRule

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}
  {VA VB : State k → ℕ → KM k} {e : ℕ → KM k} {N : ℕ} {MA MB : ℝ}

lemma clampN_zero (N i : ℕ) : clampN N i 0 = 0 := by
  unfold clampN
  rw [max_eq_right (by have : (0 : ℝ) ≤ i / N := by positivity
                       linarith), min_eq_left (inv_nonneg.2 (Nat.cast_nonneg _))]

lemma clampN_one (hN : 0 < N) {i : ℕ} (hi : i < N) : clampN N i 1 = (N : ℝ)⁻¹ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine clampN_lt hN zero_le_one ?_
  rwa [one_mul, Nat.floor_natCast]

/-- **The sum rule along an Euler scheme.** -/
theorem euler_sumrule (h : S.Good QL QR SR) (hr : 1 ≤ r) (hN : 0 < N) (hVA : VelOK r VA MA)
    (hVB : VelOK r VB MB) (hVBr : ∀ s, IsState r s → VB s r = QR) (he : MonoT r e) :
    S.F r (0, e, 0) = S.T r (e + ∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB e N j) (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB e N j) +
      (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun S.lam r QR (eVA VA VB e N j) (eVB VA VB e N j) +
      S.lam / 2 * ∫ t in (0 : ℝ)..1, dl r * ∑ l ∈ range (r + 1),
        S.Rem r (ePath VA VB e N t) (eA VA VB e N t) (eB VA VB e N t) l := by
  have hst : ∀ i < N, IsState r (eSt VA VB e N i) := fun i hi => eSt_state hN hVA hVB he hi.le
  have hA := lipPath_clamp hN e (eVA VA VB e N) (M := MA) (fun i hi => hVA.bd _ (hst i hi))
    fun t ht => (ePath_state hN hVA hVB he ht).2.1
  have hB0 := lipPath_clamp hN 0 (eVB VA VB e N) (M := MB) (fun i hi => hVB.bd _ (hst i hi))
    fun t ht => by rw [zero_add]; exact (ePath_state hN hVA hVB he ht).2.2
  have hB : LipPath r (fun t => (ePath VA VB e N t).2.2) (eB VA VB e N) := by
    have e1 : (fun t => (ePath VA VB e N t).2.2) = fun t => 0 + ∑ i ∈ range N, clampN N i t • eVB VA VB e N i :=
      funext fun t => by simp [ePath]
    rw [e1]; exact hB0
  have hbr : ∀ t ∈ Set.Icc (0 : ℝ) 1, (ePath VA VB e N t).2.2 r = (ePath VA VB e N 0).2.2 r + t • QR := fun t ht => by
    simp only [ePath, Finset.sum_apply, Pi.smul_apply, clampN_zero, zero_smul, Finset.sum_const_zero, Pi.zero_apply,
      zero_add]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [show eVB VA VB e N i r = QR from hVBr _ (hst i (Finset.mem_range.1 hi))], ← Finset.sum_smul,
      sum_clampN_one hN ht.1 ht.2]
  have hA' : LipPath r (fun t => (ePath VA VB e N t).2.1) (eA VA VB e N) := hA
  have key := lem_sumrule_a h hr hA' hB hbr
  have e0a : (ePath VA VB e N 0).2.1 = e := by simp [ePath, clampN_zero]
  have e0b : (ePath VA VB e N 0).2.2 = 0 := by simp [ePath, clampN_zero]
  have e1a : (ePath VA VB e N 1).2.1 = e + ∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB e N j := by
    simp only [ePath]
    rw [Finset.sum_congr rfl fun i hi => by rw [clampN_one hN (Finset.mem_range.1 hi)]]
  have e1b : (ePath VA VB e N 1).2.2 = ∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB e N j := by
    simp only [ePath]
    rw [Finset.sum_congr rfl fun i hi => by rw [clampN_one hN (Finset.mem_range.1 hi)]]
  have hBi := integral_step hN fun j => Bfun S.lam r QR (eVA VA VB e N j) (eVB VA VB e N j)
  rw [e0a, e0b, e1a, e1b] at key
  rw [key]
  have e2 : (∫ t in (0 : ℝ)..1, Bfun S.lam r QR (eA VA VB e N t) (eB VA VB e N t)) =
      (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun S.lam r QR (eVA VA VB e N j) (eVB VA VB e N j) := hBi
  rw [e2]
  rfl

end SumRule

/-! ### The retained field and the class `𝔖_ε` -/

/-- `e_l = ε(1 + lδ)I` (frozen beyond `r`). -/
def eps0 (r : ℕ) (ε : ℝ) : ℕ → KM k := fun l => (ε * (1 + (min l r : ℕ) * dl r)) • (1 : KM k)

lemma eps0_le_two {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (l : ℕ) : ε * (1 + (min l r : ℕ) * dl r) ≤ 2 * ε := by
  have : ((min l r : ℕ) : ℝ) * dl r ≤ 1 := by
    have h1 : ((min l r : ℕ) : ℝ) ≤ r := by exact_mod_cast min_le_right l r
    have h2 : (r : ℝ) * dl r ≤ 1 := by
      unfold dl; rw [mul_inv_le_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_right h1 (dl_pos r).le).trans h2
  nlinarith [hε.1]

lemma eps0_coef_nonneg {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (l : ℕ) : 0 ≤ ε * (1 + (min l r : ℕ) * dl r) :=
  mul_nonneg hε.1.le (by have := (dl_pos r).le; positivity)

lemma eps0_mono {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) : MonoT r (eps0 (k := k) r ε) := by
  refine ⟨Matrix.PosSemidef.one.smul (eps0_coef_nonneg hε 0), fun l hl => ?_⟩
  have e : eps0 (k := k) r ε (l + 1) - eps0 r ε l = (ε * dl r) • (1 : KM k) := by
    simp only [eps0, ← sub_smul, min_eq_left (Nat.succ_le_of_lt hl), min_eq_left hl.le]
    congr 1; push_cast; ring
  rw [e]; exact Matrix.PosSemidef.one.smul (mul_nonneg hε.1.le (dl_pos r).le)

lemma eps0_entry {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (l : ℕ) (i j : Fin k) : |eps0 (k := k) r ε l i j| ≤ 2 := by
  simp only [eps0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [abs_mul, abs_of_nonneg (eps0_coef_nonneg hε l)]
  have h1 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have := eps0_le_two (r := r) hε l
  nlinarith [abs_nonneg (if i = j then (1 : ℝ) else 0), eps0_coef_nonneg (r := r) hε l, hε.2]

lemma frob_smul_one (c : ℝ) (Q : KM k) : frob (c • (1 : KM k)) Q = c * trace Q := by
  simp only [frob, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, trace, Matrix.diag]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

lemma frob_eps0 {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {QR : KM k} (hQR : QR.PosSemidef) :
    frob (eps0 (k := k) r ε r) QR ≤ 2 * ε * trace QR := by
  rw [eps0, frob_smul_one]
  exact mul_le_mul_of_nonneg_right (eps0_le_two hε r) hQR.trace_nonneg

/-- `QL − Σ cᵢ Aᵢ ⪰ 0` for `Aᵢ ⪯ QL` and `Σ cᵢ ≤ 1`. -/
lemma psd_sub_comb {ι : Type*} (s : Finset ι) {Q : KM k} (hQ : Q.PosSemidef) {c : ι → ℝ} {A : ι → KM k}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hs : ∑ i ∈ s, c i ≤ 1) (hA : ∀ i ∈ s, (Q - A i).PosSemidef) :
    (Q - ∑ i ∈ s, c i • A i).PosSemidef := by
  have e : Q - ∑ i ∈ s, c i • A i = (1 - ∑ i ∈ s, c i) • Q + ∑ i ∈ s, c i • (Q - A i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]; abel
  rw [e]
  refine (hQ.smul (by linarith)).add ?_
  exact Matrix.posSemidef_sum _ fun i hi => (hA i hi).smul (hc i hi)

section SEpsPath

variable {VA VB : State k → ℕ → KM k} {N : ℕ} {MA MB ε : ℝ} {QL QR : KM k}

/-- The Euler path stays in `𝔖_ε`. -/
lemma ePath_SEps (hN : 0 < N) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hQL : QL.PosSemidef) (hVA : VelOK r VA MA)
    (hVB : VelOK r VB MB) (hVAr : ∀ s, IsState r s → (QL - VA s r).PosSemidef)
    (hVBr : ∀ s, IsState r s → VB s r = QR) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    SEps r QL QR ε (ePath VA VB (eps0 r ε) N t) := by
  have he := eps0_mono (k := k) (r := r) hε
  have hst : ∀ i ∈ range N, IsState r (eSt VA VB (eps0 r ε) N i) := fun i hi =>
    eSt_state hN hVA hVB he (Finset.mem_range.1 hi).le
  have hs := ePath_state hN hVA hVB he ht
  have hc := fun i (_ : i ∈ range N) => clampN_nonneg N i t
  refine ⟨ht, ?_, fun l hl => ?_, ?_, hs.2.2, ?_⟩
  · simp only [ePath, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    have : eps0 (k := k) r ε 0 = ε • (1 : KM k) := by simp [eps0]
    rw [this, add_sub_cancel_left]
    exact Matrix.posSemidef_sum _ fun i hi => ((hVA.mono _ (hst i hi)).zero).smul (hc i hi)
  · simp only [ePath, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    have e1 : eps0 (k := k) r ε (l + 1) - eps0 r ε l = (ε * dl r) • (1 : KM k) := by
      simp only [eps0, ← sub_smul, min_eq_left (Nat.succ_le_of_lt hl), min_eq_left hl.le]
      congr 1; push_cast; ring
    have e2 : eps0 (k := k) r ε (l + 1) + ∑ i ∈ range N, clampN N i t • eVA VA VB (eps0 r ε) N i (l + 1) -
        (eps0 r ε l + ∑ i ∈ range N, clampN N i t • eVA VA VB (eps0 r ε) N i l) - (ε * dl r) • (1 : KM k) =
        ∑ i ∈ range N, clampN N i t • (eVA VA VB (eps0 r ε) N i (l + 1) - eVA VA VB (eps0 r ε) N i l) := by
      rw [← e1]; simp only [smul_sub, Finset.sum_sub_distrib]; abel
    rw [e2]
    exact Matrix.posSemidef_sum _ fun i hi => ((hVA.mono _ (hst i hi)).step l hl).smul (hc i hi)
  · simp only [ePath, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    have h1 := psd_sub_comb (range N) hQL hc (by rw [sum_clampN_one hN ht.1 ht.2]; exact ht.2)
      fun i hi => hVAr _ (hst i hi)
    have h2 : (2 * ε - ε * (1 + (min r r : ℕ) * dl r)) • (1 : KM k) |>.PosSemidef :=
      Matrix.PosSemidef.one.smul (by linarith [eps0_le_two (r := r) hε r])
    have := h1.add h2
    convert this using 1
    simp only [eps0, sub_smul, two_mul, add_smul]; abel
  · simp only [ePath, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_congr rfl fun i hi => by rw [show eVB VA VB (eps0 r ε) N i r = QR from hVBr _ (hst i hi)],
      ← Finset.sum_smul, sum_clampN_one hN ht.1 ht.2]

end SEpsPath

/-! ### The free energy along an Euler scheme -/

section Core

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} {VA VB : State k → ℕ → KM k} {N : ℕ} {MA MB ε : ℝ}

/-- If the remainder along the Euler path is at most `X`, then `𝔽_n` is within `λε tr Q_R + (λ/2)X` of
`𝒫(Ā, B̄)`, the averages of the frozen velocities. -/
theorem euler_core (h : S.Good QL QR SR) (hr : 1 ≤ r) (hN : 0 < N) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hVA : VelOK r VA MA) (hVB : VelOK r VB MB) (hVBr : ∀ s, IsState r s → VB s r = QR) {X : ℝ}
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, dl r * ∑ l ∈ range (r + 1),
      |S.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l| ≤ X)
    (hBf : Bfun S.lam r QR (∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j)
        (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j) =
      (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun S.lam r QR (eVA VA VB (eps0 r ε) N j) (eVB VA VB (eps0 r ε) N j)) :
    |S.FF - S.P r QR (∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j)
        (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j)| ≤ S.lam * ε * trace QR + S.lam / 2 * X := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he := eps0_mono (k := k) (r := r) hε
  have hst : ∀ i ∈ range N, IsState r (eSt VA VB (eps0 r ε) N i) := fun i hi =>
    eSt_state hN hVA hVB he (Finset.mem_range.1 hi).le
  have hAm : MonoT r (∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j) :=
    monoT_sum _ fun j hj => (hVA.mono _ (hst j hj)).smul (inv_nonneg.2 hN'.le)
  have hBm : MonoT r (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j) :=
    monoT_sum _ fun j hj => (hVB.mono _ (hst j hj)).smul (inv_nonneg.2 hN'.le)
  have key := euler_sumrule h hr hN hVA hVB hVBr he
  have hb := lem_sumrule_b h hr hAm hBm he
  have hf := frob_eps0 (r := r) hε h.hQR
  set I := ∫ t in (0 : ℝ)..1, dl r * ∑ l ∈ range (r + 1),
    S.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l
  have hI : |I| ≤ X := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := X)
      (f := fun t => dl r * ∑ l ∈ range (r + 1),
        S.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l)
      fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dl_pos r)]
        exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (dl_pos r).le).trans
          (hX t ⟨ht.1.le, ht.2⟩)
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at this
    exact this
  rw [add_comm (eps0 r ε)] at key
  have hP : S.P r QR (∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j)
      (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j) = S.T r (∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j)
      (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j) +
      (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun S.lam r QR (eVA VA VB (eps0 r ε) N j) (eVB VA VB (eps0 r ε) N j) := by
    rw [Sys.P, hBf]
  rw [hP]
  have hl := h.hlam
  rw [abs_le] at hI ⊢
  constructor <;> nlinarith [hb.1.1, hb.1.2, hb.2.1, hb.2.2, hI.1, hI.2]

end Core

/-! ### Closeness of the path to its nodes -/

section Close

variable {VA VB : State k → ℕ → KM k} {N : ℕ} {MA MB ε : ℝ}

lemma euler_close (hN : 0 < N) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hVA : VelOK r VA MA) (hVB : VelOK r VB MB)
    (hMA : 0 ≤ MA) (hMB : 0 ≤ MB) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    SClose ((N : ℝ)⁻¹ * (1 + MA + MB)) (ePath VA VB (eps0 r ε) N t) (eSt VA VB (eps0 r ε) N ⌊t * N⌋₊) ∧
      ePath VA VB (eps0 r ε) N t ∈ boxS r (2 + 2 * MA + 2 * MB) ∧
      eSt VA VB (eps0 r ε) N ⌊t * N⌋₊ ∈ boxS r (2 + 2 * MA + 2 * MB) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he := eps0_mono (k := k) (r := r) hε
  have hjN := floor_le_N hN ht.1 ht.2
  have hsj := eSt_state hN hVA hVB he hjN
  have hst : ∀ i < N, IsState r (eSt VA VB (eps0 r ε) N i) := fun i hi => eSt_state hN hVA hVB he hi.le
  obtain ⟨ea, eb⟩ := ePath_eq VA VB (eps0 r ε) N hN ht.1 ht.2
  set d := t - (⌊t * N⌋₊ : ℝ) / N with hd
  have hd0 : 0 ≤ d := by have := floor_div_le hN ht.1; rw [hd]; linarith
  have hd1 : d ≤ (N : ℝ)⁻¹ := by
    have := lt_floor_div hN (t := t)
    have e : ((⌊t * N⌋₊ : ℝ) + 1) / N = (⌊t * N⌋₊ : ℝ) / N + (N : ℝ)⁻¹ := by field_simp
    rw [hd]; linarith
  have hAe : ∀ l a b, |eA VA VB (eps0 r ε) N t l a b| ≤ MA := fun l a b => hVA.bd _ hsj l a b
  have hBe : ∀ l a b, |eB VA VB (eps0 r ε) N t l a b| ≤ MB := fun l a b => hVB.bd _ hsj l a b
  have da : ∀ l a b, (ePath VA VB (eps0 r ε) N t).2.1 l a b - (eSt VA VB (eps0 r ε) N ⌊t * N⌋₊).2.1 l a b =
      d * eA VA VB (eps0 r ε) N t l a b := fun l a b => by
    rw [ea]; simp [Pi.add_apply, Matrix.add_apply]
  have db : ∀ l a b, (ePath VA VB (eps0 r ε) N t).2.2 l a b - (eSt VA VB (eps0 r ε) N ⌊t * N⌋₊).2.2 l a b =
      d * eB VA VB (eps0 r ε) N t l a b := fun l a b => by
    rw [eb]; simp [Pi.add_apply, Matrix.add_apply]
  have hdA : ∀ l a b, |d * eA VA VB (eps0 r ε) N t l a b| ≤ (N : ℝ)⁻¹ * MA := fun l a b => by
    rw [abs_mul, abs_of_nonneg hd0]; exact mul_le_mul hd1 (hAe l a b) (abs_nonneg _) (by positivity)
  have hdB : ∀ l a b, |d * eB VA VB (eps0 r ε) N t l a b| ≤ (N : ℝ)⁻¹ * MB := fun l a b => by
    rw [abs_mul, abs_of_nonneg hd0]; exact mul_le_mul hd1 (hBe l a b) (abs_nonneg _) (by positivity)
  have hpa : ∀ l a b, |(ePath VA VB (eps0 r ε) N t).2.1 l a b| ≤ 2 + MA := fun l a b => by
    have e1 : (ePath VA VB (eps0 r ε) N t).2.1 l a b =
        eps0 r ε l a b + (∑ i ∈ range N, clampN N i t • eVA VA VB (eps0 r ε) N i) l a b := by
      simp [ePath, Pi.add_apply, Matrix.add_apply]
    rw [e1]
    exact (abs_add_le _ _).trans (add_le_add (eps0_entry hε l a b)
      (sum_clamp_entry_le hN ht (fun i hi => hVA.bd _ (hst i hi)) l a b))
  have hpb : ∀ l a b, |(ePath VA VB (eps0 r ε) N t).2.2 l a b| ≤ MB := fun l a b =>
    sum_clamp_entry_le hN ht (fun i hi => hVB.bd _ (hst i hi)) l a b
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  refine ⟨⟨?_, fun l a b => ?_, fun l a b => ?_⟩, ⟨ePath_state hN hVA hVB he ht, fun l a b => ?_, fun l a b => ?_⟩,
    ⟨hsj, fun l a b => ?_, fun l a b => ?_⟩⟩
  · show |t - (⌊t * N⌋₊ : ℝ) / N| ≤ _
    rw [← hd, abs_of_nonneg hd0]
    exact hd1.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  · rw [da]; exact (hdA l a b).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · rw [db]; exact (hdB l a b).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · exact (hpa l a b).trans (by linarith)
  · exact (hpb l a b).trans (by linarith)
  · have := da l a b
    have h2 : |(eSt VA VB (eps0 r ε) N ⌊t * N⌋₊).2.1 l a b| ≤ |(ePath VA VB (eps0 r ε) N t).2.1 l a b| +
        |d * eA VA VB (eps0 r ε) N t l a b| := by
      have e : (eSt VA VB (eps0 r ε) N ⌊t * N⌋₊).2.1 l a b = (ePath VA VB (eps0 r ε) N t).2.1 l a b -
        d * eA VA VB (eps0 r ε) N t l a b := by linarith
      rw [e]; exact abs_sub _ _
    have h3 := hpa l a b
    have h4 := hdA l a b
    have : (N : ℝ)⁻¹ * MA ≤ MA := mul_le_of_le_one_left hMA hN1
    linarith
  · have := db l a b
    have h2 : |(eSt VA VB (eps0 r ε) N ⌊t * N⌋₊).2.2 l a b| ≤ |(ePath VA VB (eps0 r ε) N t).2.2 l a b| +
        |d * eB VA VB (eps0 r ε) N t l a b| := by
      have e : (eSt VA VB (eps0 r ε) N ⌊t * N⌋₊).2.2 l a b = (ePath VA VB (eps0 r ε) N t).2.2 l a b -
        d * eB VA VB (eps0 r ε) N t l a b := by linarith
      rw [e]; exact abs_sub _ _
    have h3 := hpb l a b
    have h4 := hdB l a b
    have : (N : ℝ)⁻¹ * MB ≤ MB := mul_le_of_le_one_left hMB hN1
    linarith

end Close

/-- A positive number below finitely many positive numbers. -/
lemma exists_pos_le_all (r : ℕ) {P : ℕ → ℝ → Prop} (hP : ∀ l ≤ r, ∃ δ > 0, ∀ δ' ∈ Set.Ioc 0 δ, P l δ') :
    ∃ δ > 0, ∀ l ≤ r, P l δ := by
  choose! δ hδ hPδ using hP
  refine ⟨(range (r + 1)).inf' ⟨0, by simp⟩ δ, (Finset.lt_inf'_iff _).2 fun l hl =>
    hδ l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)), fun l hl => hPδ l hl _ ⟨?_, ?_⟩⟩
  · exact (Finset.lt_inf'_iff _).2 fun l hl => hδ l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
  · exact Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hl))

/-! ### Elementary bounds -/

lemma frob_entry_le {X Y : KM k} {x y : ℝ} (hX : ∀ a b, |X a b| ≤ x) (hY : ∀ a b, |Y a b| ≤ y) :
    |frob X Y| ≤ k * k * x * y := by
  unfold frob
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a, |∑ b, X a b * Y a b| ≤ ∑ a : Fin k, ∑ b : Fin k, x * y :=
        Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
          rw [abs_mul]; exact mul_le_mul (hX a b) (hY a b) (abs_nonneg _) ((abs_nonneg _).trans (hX a b)))
    _ = k * k * x * y := by simp [Finset.sum_const, Finset.card_univ]; ring

lemma frob_sum_left {ι : Type*} (s : Finset ι) (c : ℝ) (A : ι → KM k) (B : KM k) :
    frob (∑ j ∈ s, c • A j) B = c * ∑ j ∈ s, frob (A j) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frob]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ← ih]
    simp only [frob, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frob_sum_right {ι : Type*} (s : Finset ι) (c : ℝ) (A : KM k) (B : ι → KM k) :
    frob A (∑ j ∈ s, c • B j) = c * ∑ j ∈ s, frob A (B j) := by
  rw [frob_comm, frob_sum_left]
  congr 1
  exact Finset.sum_congr rfl fun j _ => frob_comm _ _

lemma Bfun_sum_left {N : ℕ} (lam : ℝ) (QR : KM k) (A : ℕ → ℕ → KM k) (B : ℕ → KM k) :
    Bfun lam r QR (∑ j ∈ range N, (N : ℝ)⁻¹ • A j) B = (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun lam r QR (A j) B := by
  unfold Bfun
  simp only [Finset.sum_apply, Pi.smul_apply, frob_sum_left]
  have e : ∑ x ∈ range (r + 1), (N : ℝ)⁻¹ * ∑ j ∈ range N, frob (A j x) (B x) =
      (N : ℝ)⁻¹ * ∑ j ∈ range N, ∑ x ∈ range (r + 1), frob (A j x) (B x) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [e]
  have e2 : ∀ j ∈ range N, lam / 2 * (frob (A j r) QR - dl r * ∑ l ∈ range (r + 1), frob (A j l) (B l)) =
      lam / 2 * frob (A j r) QR - lam / 2 * dl r * ∑ l ∈ range (r + 1), frob (A j l) (B l) := fun j _ => by ring
  rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma Bfun_sum_right {N : ℕ} (hN : 0 < N) (lam : ℝ) (QR : KM k) (A : ℕ → KM k) (B : ℕ → ℕ → KM k) :
    Bfun lam r QR A (∑ j ∈ range N, (N : ℝ)⁻¹ • B j) = (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun lam r QR A (B j) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold Bfun
  simp only [Finset.sum_apply, Pi.smul_apply, frob_sum_right]
  have e : ∑ x ∈ range (r + 1), (N : ℝ)⁻¹ * ∑ j ∈ range N, frob (A x) (B j x) =
      (N : ℝ)⁻¹ * ∑ j ∈ range N, ∑ x ∈ range (r + 1), frob (A x) (B j x) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [e]
  have e2 : ∀ j ∈ range N, lam / 2 * (frob (A r) QR - dl r * ∑ l ∈ range (r + 1), frob (A l) (B j l)) =
      lam / 2 * frob (A r) QR - lam / 2 * dl r * ∑ l ∈ range (r + 1), frob (A l) (B j l) := fun j _ => by ring
  rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

lemma Sys.P_congr (S : Sys n p k) (QR : KM k) {A A' B B' : ℕ → KM k} (ha : ∀ l ≤ r, A l = A' l)
    (hb : ∀ l ≤ r, B l = B' l) : S.P r QR A B = S.P r QR A' B' := by
  unfold Sys.P Sys.T
  rw [S.F_congr ha hb, Bfun_congr _ _ ha hb]

lemma Bfun_bdd {QL QR : KM k} (lam : ℝ) {A B : ℕ → KM k} (hA : A ∈ KA r QL) (hB : B ∈ KB r QR) :
    |Bfun lam r QR A B| ≤ |lam| * (k * k * trace QL * trace QR) := by
  have hQR : QR.PosSemidef := by rw [← hB.2]; exact hB.1.psd r le_rfl
  have hf : ∀ l ≤ r, |frob (A l) (B l)| ≤ k * k * trace QL * trace QR := fun l hl =>
    frob_entry_le (fun a b => by simpa [trunc_le hl] using KA_entry hA l a b)
      (fun a b => by simpa [trunc_le hl] using KB_entry hB l a b)
  have h1 : |frob (A r) QR| ≤ k * k * trace QL * trace QR := by have := hf r le_rfl; rwa [hB.2] at this
  have h2 : |dl r * ∑ l ∈ range (r + 1), frob (A l) (B l)| ≤ k * k * trace QL * trace QR := by
    rw [abs_mul, abs_of_pos (dl_pos r)]
    calc dl r * |∑ l ∈ range (r + 1), frob (A l) (B l)| ≤ dl r * ∑ l ∈ range (r + 1), k * k * trace QL * trace QR :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl =>
            hf l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))) (dl_pos r).le
      _ = k * k * trace QL * trace QR := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        have : dl r * ((r + 1 : ℕ) : ℝ) = 1 := by unfold dl; push_cast; field_simp
        rw [this, one_mul]
  unfold Bfun
  rw [abs_mul, abs_div, abs_two]
  have := abs_sub (frob (A r) QR) (dl r * ∑ l ∈ range (r + 1), frob (A l) (B l))
  have hc : 0 ≤ (k : ℝ) * k * trace QL * trace QR := (abs_nonneg _).trans h1
  nlinarith [abs_nonneg lam]

/-- `𝒫` is bounded on `𝒦_A × 𝒦_B`. -/
lemma Sys.Good.P_bdd {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) :
    ∃ C, ∀ A ∈ KA r QL, ∀ B ∈ KB r QR, |S.P r QR A B| ≤ C := by
  obtain ⟨C, hC⟩ := h.T_bdd (r := r)
  exact ⟨C + |S.lam| * (k * k * trace QL * trace QR), fun A hA B hB =>
    (abs_add_le _ _).trans (add_le_add (hC A hA B hB) (Bfun_bdd _ hA hB))⟩

/-! ### Following one overlap -/

lemma SClose.mono {δ δ' : ℝ} {x y : State k} (h : SClose δ x y) (hδ : δ ≤ δ') : SClose δ' x y :=
  ⟨h.1.trans hδ, fun l i j => (h.2.1 l i j).trans hδ, fun l i j => (h.2.2 l i j).trans hδ⟩

/-- `err = λε tr Q_R + (λ/2) tr Q_L (√(ω + θ_p) + δ tr Q_R)`. -/
def errB (n p r : ℕ) (QL QR : KM k) (lam ε om : ℝ) : ℝ :=
  lam * ε * trace QR + lam / 2 * trace QL * (√(om + thetaP n p r QR lam ε) + dl r * trace QR)

lemma dl_mul_succ (r : ℕ) : dl r * ((r + 1 : ℕ) : ℝ) = 1 := by unfold dl; push_cast; field_simp

lemma sum_trunc_const {N : ℕ} (hN : 0 < N) (B : ℕ → KM k) :
    ∑ j ∈ range N, (N : ℝ)⁻¹ • B = B := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN', one_smul]

lemma KA_avg {N : ℕ} (hN : 0 < N) {QL : KM k} (hQL : QL.PosSemidef) {A : ℕ → ℕ → KM k} (hA : ∀ j ∈ range N, A j ∈ KA r QL) :
    ∑ j ∈ range N, (N : ℝ)⁻¹ • A j ∈ KA r QL := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨monoT_sum _ fun j hj => (hA j hj).1.smul (inv_nonneg.2 hN'.le), ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply]
  refine psd_sub_comb _ hQL (fun _ _ => inv_nonneg.2 hN'.le) ?_ fun j hj => (hA j hj).2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hN'.ne']

section Follow

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} {ε om : ℝ}

/-- **`thm:upper_brouwer` (a), (b), second bound, at fixed `B`**: following `Γ_L¹²` with `A`, the Euler scheme gives a
point `Ā ∈ 𝒦_A` with `|𝔽_n − 𝒫(Ā, B)| ≤ err + κ`. -/
theorem approx_follow_L (h : S.Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hW : ∀ s : State k, SEps r QL QR ε s → S.Wbr r s ≤ om) {B : ℕ → KM k} (hB : B ∈ KB r QR) {κ : ℝ}
    (hκ : 0 < κ) : ∃ A ∈ KA r QL, |S.FF - S.P r QR A B| ≤ errB n p r QL QR S.lam ε om + κ := by
  have hQL := h.hQL
  have hQR := h.hQR
  have hl := h.hlam
  set VA : State k → ℕ → KM k := fun s => trunc r (S.ell r s) with hVAdef
  set VB : State k → ℕ → KM k := fun _ => trunc r B with hVBdef
  have hVA : VelOK r VA (trace QL) := ⟨fun s hs => monoT_trunc (lem_cascade_iii h hr hs).2.2.1,
    fun s hs l i j => KA_entry (lem_cascade_iii h hr hs).2.2 l i j⟩
  have hVB : VelOK r VB (trace QR) := ⟨fun _ _ => monoT_trunc hB.1, fun _ _ l i j => KB_entry hB l i j⟩
  have hVAr : ∀ s, IsState r s → (QL - VA s r).PosSemidef := fun s hs => by
    simp only [hVAdef, trunc_le le_rfl]; exact (lem_cascade_iii h hr hs).2.2.2
  have hVBr : ∀ s, IsState r s → VB s r = QR := fun s _ => by simp only [hVBdef, trunc_le le_rfl]; exact hB.2
  set M := 2 + 2 * trace QL + 2 * trace QR
  set κ₀ := κ / (S.lam * (k * k) * trace QR + 1) with hκ₀def
  have hden : 0 < S.lam * (k * k) * trace QR + 1 := by
    have := hQR.trace_nonneg; positivity
  have hκ₀ : 0 < κ₀ := div_pos hκ hden
  have hu : ∀ l ≤ r, ∃ δ > 0, ∀ δ' ∈ Set.Ioc 0 δ, ∀ x ∈ boxS r M, ∀ y ∈ boxS r M, SClose δ' x y →
      ∀ i j, |S.ell r x l i j - S.ell r y l i j| ≤ κ₀ := fun l hl => by
    obtain ⟨δ, hδ, H⟩ := unif_cont_state (isCompact_boxS (k := k) (r := r) M)
      ((lem_cascade_iv h hr hl).2.mono fun x hx => hx.1) hκ₀
    exact ⟨δ, hδ, fun δ' hδ' x hx y hy hxy => H x hx y hy (hxy.mono hδ'.2)⟩
  obtain ⟨δ₀, hδ₀, hU⟩ := exists_pos_le_all r hu
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + trace QL + trace QR) / δ₀)
  have hN0 : 0 < N := by
    have : 0 < (1 + trace QL + trace QR) / δ₀ := by have := hQL.trace_nonneg; have := hQR.trace_nonneg; positivity
    exact_mod_cast this.trans hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNδ : (N : ℝ)⁻¹ * (1 + trace QL + trace QR) ≤ δ₀ := by
    rw [div_lt_iff₀ hδ₀] at hN
    rw [inv_mul_le_iff₀ hN']; linarith
  set X := trace QL * √(om + thetaP n p r QR S.lam ε) + (k * k) * κ₀ * (2 * trace QR)
  have hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, dl r * ∑ l ∈ range (r + 1),
      |S.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l| ≤ X := by
    intro t ht
    obtain ⟨hcl, hbs, hbj⟩ := euler_close hN0 hε hVA hVB hQL.trace_nonneg hQR.trace_nonneg ht
    have hs : IsState r (ePath VA VB (eps0 r ε) N t) := hbs.1
    have hSE := ePath_SEps hN0 hε hQL hVA hVB hVAr hVBr ht
    obtain ⟨o1, o2, -, -⟩ := lem_onesided h hr hs
    have hth := lem_skew_vanish_theta h hε hSE
    have hW' : S.W r (ePath VA VB (eps0 r ε) N t) ≤ om + thetaP n p r QR S.lam ε := by
      linarith [hth.2, hW _ hSE]
    have hρ := (lem_cascade_iii h hr hs).2.1
    have hlev : ∀ l ∈ range (r + 1),
        |S.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l| ≤
          |S.cl r (ePath VA VB (eps0 r ε) N t) l| + (k * k) * κ₀ * (2 * trace QR) := fun l hl => by
      have hlr : l ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      rw [o1 _ _ l hlr]
      refine (abs_add_le _ _).trans (add_le_add le_rfl (frob_entry_le (fun a b => ?_) fun a b => ?_))
      · show |(S.ell r _ l - trunc r (S.ell r (eSt VA VB (eps0 r ε) N ⌊t * N⌋₊)) l) a b| ≤ κ₀
        rw [trunc_le hlr, Matrix.sub_apply]
        exact hU l hlr _ hbs _ hbj (hcl.mono hNδ) a b
      · show |(S.rho r _ l - trunc r B l) a b| ≤ 2 * trace QR
        rw [Matrix.sub_apply]
        have h1 := KA_entry hρ l a b
        have h2 := KB_entry hB l a b
        rw [trunc_le hlr] at h1
        linarith [abs_sub (S.rho r (ePath VA VB (eps0 r ε) N t) l a b) (trunc r B l a b)]
    calc dl r * ∑ l ∈ range (r + 1), |S.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t)
          (eB VA VB (eps0 r ε) N t) l|
        ≤ dl r * ∑ l ∈ range (r + 1), (|S.cl r (ePath VA VB (eps0 r ε) N t) l| + (k * k) * κ₀ * (2 * trace QR)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlev) (dl_pos r).le
      _ = dl r * ∑ l ∈ range (r + 1), |S.cl r (ePath VA VB (eps0 r ε) N t) l| + (k * k) * κ₀ * (2 * trace QR) := by
          rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            dl_mul_succ, one_mul]
      _ ≤ X := add_le_add ((o2).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW') hQL.trace_nonneg)) le_rfl
  have hBbar : ∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j = trunc r B := sum_trunc_const hN0 _
  have hBf : Bfun S.lam r QR (∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j)
      (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j) =
      (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun S.lam r QR (eVA VA VB (eps0 r ε) N j) (eVB VA VB (eps0 r ε) N j) := by
    rw [hBbar, Bfun_sum_left]; rfl
  have core := euler_core h hr hN0 hε hVA hVB hVBr hX hBf
  have he := eps0_mono (k := k) (r := r) hε
  have hAbar : ∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j ∈ KA r QL :=
    KA_avg hN0 hQL fun j hj => by
      have hs := eSt_state hN0 hVA hVB he (Finset.mem_range.1 hj).le
      exact ⟨hVA.mono _ hs, hVAr _ hs⟩
  refine ⟨_, hAbar, ?_⟩
  rw [hBbar, S.P_congr QR (A' := ∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j) (B' := B)
    (fun l _ => rfl) (fun l hl => trunc_le hl)] at core
  refine core.trans ?_
  have hk : S.lam / 2 * ((k * k) * κ₀ * (2 * trace QR)) ≤ κ := by
    rw [hκ₀def]
    have : S.lam / 2 * ((k * k) * (κ / (S.lam * (k * k) * trace QR + 1)) * (2 * trace QR)) =
        κ * (S.lam * (k * k) * trace QR / (S.lam * (k * k) * trace QR + 1)) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right hκ.le ((div_le_one hden).2 (by linarith))
  have hpos : 0 ≤ S.lam / 2 * trace QL * (dl r * trace QR) := by
    have := hQL.trace_nonneg; have := hQR.trace_nonneg; have := (dl_pos r).le; positivity
  unfold errB
  nlinarith

/-- `B_l = ρ_l` for `l < r` and `B_r = Q_R`. -/
def Brho (S : Sys n p k) (r : ℕ) (QR : KM k) (s : State k) : ℕ → KM k :=
  fun l => if l < r then S.rho r s l else if l = r then QR else 0

lemma Brho_r (s : State k) : Brho S r QR s r = QR := by simp [Brho]
lemma Brho_lt (s : State k) {l : ℕ} (hl : l < r) : Brho S r QR s l = S.rho r s l := by simp [Brho, hl]

lemma Brho_KB (h : S.Good QL QR SR) (hr : 1 ≤ r) {s : State k} (hs : IsState r s) : Brho S r QR s ∈ KB r QR := by
  have hρ := (lem_cascade_iii h hr hs).2.1
  refine ⟨⟨by rw [Brho_lt s (by omega)]; exact hρ.1.zero, fun l hl => ?_⟩, Brho_r s⟩
  rcases (Nat.succ_le_of_lt hl).lt_or_eq with h1 | h1
  · rw [Brho_lt s h1, Brho_lt s hl]; exact hρ.1.step l hl
  · rw [show l + 1 = r from h1, Brho_r, Brho_lt s hl]
    have := hρ.2.add (hρ.1.le_last (r := r) hl.le)
    convert this using 1; abel

/-- **`thm:upper_brouwer` (b), first bound, at fixed `A`**: following `Γ_R¹²` with `B` (and `B_r = Q_R`), the Euler
scheme gives a point `B̄ ∈ 𝒦_B` with `|𝔽_n − 𝒫(A, B̄)| ≤ err + κ`. -/
theorem approx_follow_R (h : S.Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hW : ∀ s : State k, SEps r QL QR ε s → S.Wbr r s ≤ om) {A : ℕ → KM k} (hA : A ∈ KA r QL) {κ : ℝ}
    (hκ : 0 < κ) : ∃ B ∈ KB r QR, |S.FF - S.P r QR A B| ≤ errB n p r QL QR S.lam ε om + κ := by
  have hQL := h.hQL
  have hQR := h.hQR
  have hl := h.hlam
  set VA : State k → ℕ → KM k := fun _ => trunc r A with hVAdef
  set VB : State k → ℕ → KM k := fun s => Brho S r QR s with hVBdef
  have hVA : VelOK r VA (trace QL) := ⟨fun _ _ => monoT_trunc hA.1, fun _ _ l i j => KA_entry hA l i j⟩
  have hVB : VelOK r VB (trace QR) := ⟨fun s hs => (Brho_KB h hr hs).1, fun s hs l i j => by
    have := KB_entry (Brho_KB h hr hs) l i j
    by_cases hlr : l ≤ r
    · rwa [trunc_le hlr] at this
    · simp only [hVBdef, Brho, if_neg (show ¬ l < r by omega), if_neg (show l ≠ r by omega), Matrix.zero_apply,
        abs_zero]; exact hQR.trace_nonneg⟩
  have hVAr : ∀ s, IsState r s → (QL - VA s r).PosSemidef := fun s _ => by
    simp only [hVAdef, trunc_le le_rfl]; exact hA.2
  have hVBr : ∀ s, IsState r s → VB s r = QR := fun s _ => Brho_r s
  set M := 2 + 2 * trace QL + 2 * trace QR
  set κ₀ := κ / (S.lam * (k * k) * trace QL + 1) with hκ₀def
  have hden : 0 < S.lam * (k * k) * trace QL + 1 := by
    have := hQL.trace_nonneg; positivity
  have hκ₀ : 0 < κ₀ := div_pos hκ hden
  have hu : ∀ l ≤ r, ∃ δ > 0, ∀ δ' ∈ Set.Ioc 0 δ, ∀ x ∈ boxS r M, ∀ y ∈ boxS r M, SClose δ' x y →
      ∀ i j, |S.rho r x l i j - S.rho r y l i j| ≤ κ₀ := fun l hl => by
    obtain ⟨δ, hδ, H⟩ := unif_cont_state (isCompact_boxS (k := k) (r := r) M)
      ((lem_cascade_iv h hr hl).1.mono fun x hx => hx.1) hκ₀
    exact ⟨δ, hδ, fun δ' hδ' x hx y hy hxy => H x hx y hy (hxy.mono hδ'.2)⟩
  obtain ⟨δ₀, hδ₀, hU⟩ := exists_pos_le_all r hu
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + trace QL + trace QR) / δ₀)
  have hN0 : 0 < N := by
    have : 0 < (1 + trace QL + trace QR) / δ₀ := by have := hQL.trace_nonneg; have := hQR.trace_nonneg; positivity
    exact_mod_cast this.trans hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNδ : (N : ℝ)⁻¹ * (1 + trace QL + trace QR) ≤ δ₀ := by
    rw [div_lt_iff₀ hδ₀] at hN
    rw [inv_mul_le_iff₀ hN']; linarith
  set X := trace QL * (√(om + thetaP n p r QR S.lam ε) + dl r * trace QR) + (k * k) * (2 * trace QL) * κ₀
  have hAK : trunc r A ∈ KA r QL := ⟨monoT_trunc hA.1, by rw [trunc_le le_rfl]; exact hA.2⟩
  have hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, dl r * ∑ l ∈ range (r + 1),
      |S.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l| ≤ X := by
    intro t ht
    obtain ⟨hcl, hbs, hbj⟩ := euler_close hN0 hε hVA hVB hQL.trace_nonneg hQR.trace_nonneg ht
    set s := ePath VA VB (eps0 r ε) N t
    set sj := eSt VA VB (eps0 r ε) N ⌊t * N⌋₊
    have hs : IsState r s := hbs.1
    have hSE := ePath_SEps hN0 hε hQL hVA hVB hVAr hVBr ht
    obtain ⟨o1, -, -, o4⟩ := lem_onesided h hr hs
    have hth := lem_skew_vanish_theta h hε hSE
    have hW' : S.W r s ≤ om + thetaP n p r QR S.lam ε := by linarith [hth.2, hW _ hSE]
    have hℓ := (lem_cascade_iii h hr hs).2.2
    have h4 := o4 (trunc r A) hAK (Brho S r QR s) (fun l hl => Brho_lt s hl) (Brho_r s)
    have hlev : ∀ l ∈ range (r + 1), |S.Rem r s (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l| ≤
        |S.Rem r s (trunc r A) (Brho S r QR s) l| + (k * k) * (2 * trace QL) * κ₀ := fun l hl => by
      have hlr : l ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have e : S.Rem r s (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l =
          S.Rem r s (trunc r A) (Brho S r QR s) l + frob (S.ell r s l - trunc r A l) (Brho S r QR s l - Brho S r QR sj l) := by
        rw [o1 _ _ l hlr, o1 _ _ l hlr]
        show S.cl r s l + frob (S.ell r s l - trunc r A l) (S.rho r s l - Brho S r QR sj l) = _
        simp only [frob_sub_right]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl (frob_entry_le (fun a b => ?_) fun a b => ?_))
      · rw [Matrix.sub_apply]
        have h1 := KA_entry hℓ l a b
        have h2 := KA_entry hA l a b
        rw [trunc_le hlr] at h1 h2
        rw [trunc_le hlr]
        linarith [abs_sub (S.ell r s l a b) (A l a b)]
      · rcases hlr.lt_or_eq with h1 | h1
        · rw [Brho_lt s h1, Brho_lt sj h1]; exact hU l hlr _ hbs _ hbj (hcl.mono hNδ) a b
        · subst h1; rw [Brho_r, Brho_r, sub_self, Matrix.zero_apply, abs_zero]; exact hκ₀.le
    calc dl r * ∑ l ∈ range (r + 1), |S.Rem r s (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l|
        ≤ dl r * ∑ l ∈ range (r + 1), (|S.Rem r s (trunc r A) (Brho S r QR s) l| + (k * k) * (2 * trace QL) * κ₀) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlev) (dl_pos r).le
      _ = dl r * ∑ l ∈ range (r + 1), |S.Rem r s (trunc r A) (Brho S r QR s) l| + (k * k) * (2 * trace QL) * κ₀ := by
          rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            dl_mul_succ, one_mul]
      _ ≤ X := add_le_add (h4.trans (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hW') le_rfl)
            hQL.trace_nonneg)) le_rfl
  have hAbar : ∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j = trunc r A := sum_trunc_const hN0 _
  have hBf : Bfun S.lam r QR (∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j)
      (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j) =
      (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun S.lam r QR (eVA VA VB (eps0 r ε) N j) (eVB VA VB (eps0 r ε) N j) := by
    rw [hAbar, Bfun_sum_right hN0]; rfl
  have core := euler_core h hr hN0 hε hVA hVB hVBr hX hBf
  have he := eps0_mono (k := k) (r := r) hε
  have hBbar : ∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j ∈ KB r QR := by
    refine ⟨monoT_sum _ fun j hj => (hVB.mono _ (eSt_state hN0 hVA hVB he (Finset.mem_range.1 hj).le)).smul
      (inv_nonneg.2 hN'.le), ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_congr rfl fun j hj => by
      rw [show eVB VA VB (eps0 r ε) N j r = QR from hVBr _ (eSt_state hN0 hVA hVB he (Finset.mem_range.1 hj).le)],
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN'.ne', one_smul]
  refine ⟨_, hBbar, ?_⟩
  rw [hAbar, S.P_congr QR (A' := A) (B' := ∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j)
    (fun l hl => trunc_le hl) (fun l _ => rfl)] at core
  refine core.trans ?_
  have hk : S.lam / 2 * ((k * k) * (2 * trace QL) * κ₀) ≤ κ := by
    rw [hκ₀def]
    have : S.lam / 2 * ((k * k) * (2 * trace QL) * (κ / (S.lam * (k * k) * trace QL + 1))) =
        κ * (S.lam * (k * k) * trace QL / (S.lam * (k * k) * trace QL + 1)) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right hκ.le ((div_le_one hden).2 (by linarith))
  unfold errB
  nlinarith

end Follow

end GaussianComparison.Cascade
