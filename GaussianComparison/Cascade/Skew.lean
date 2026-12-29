/-
Paper V, `lem:skew_vanish` (thermal and skew overlaps; `sec:interp`).

Tools first: conditional expectations `Ẽ[· | 𝒢_a]` (`dcond`) of functions of exponential growth, the tower property
with an unbounded factor, Cauchy–Schwarz, and integration by parts for the second moments of a Gaussian mark.
-/
import GaussianComparison.Cascade.Interp
import GaussianComparison.Cascade.RecIbp

open Finset Real MeasureTheory Filter Topology Matrix
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

section CondEG

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {r : ℕ} {P : ℕ → Measure M}

/-- Some exponential growth. -/
def EGf (φ : Branch M r → ℝ) : Prop := ∃ C c, EG C c φ

lemma EG.mono_c {C c c' : ℝ} {φ : Branch M r → ℝ} (h : EG C c φ) (hc : c ≤ c') : EG C c' φ where
  meas := h.meas
  hC := h.hC
  hc := h.hc.trans hc
  bd ω := (h.bd ω).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right hc
    (Finset.sum_nonneg fun i _ => norm_nonneg _))) h.hC)

lemma EG.add' {C c C' c' : ℝ} {φ ψ : Branch M r → ℝ} (h : EG C c φ) (h' : EG C' c' ψ) :
    EG (C + C') (max c c') fun ω => φ ω + ψ ω := by
  have a := h.mono_c (le_max_left c c')
  have b := h'.mono_c (le_max_right c c')
  exact ⟨h.meas.add h'.meas, add_nonneg h.hC h'.hC, a.hc, fun ω => (abs_add_le _ _).trans (by
    have := a.bd ω; have := b.bd ω; rw [add_mul]; linarith)⟩

lemma EG.mul' {C c C' c' : ℝ} {φ ψ : Branch M r → ℝ} (h : EG C c φ) (h' : EG C' c' ψ) :
    EG (C * C') (c + c') fun ω => φ ω * ψ ω :=
  ⟨h.meas.mul h'.meas, mul_nonneg h.hC h'.hC, add_nonneg h.hc h'.hc, fun ω => by
    rw [abs_mul]
    refine (mul_le_mul (h.bd ω) (h'.bd ω) (abs_nonneg _) (mul_nonneg h.hC (exp_pos _).le)).trans (le_of_eq ?_)
    rw [add_mul, exp_add]; ring⟩

lemma EG.const_mul' {C c : ℝ} {φ : Branch M r → ℝ} (h : EG C c φ) (a : ℝ) : EG (|a| * C) c fun ω => a * φ ω :=
  ⟨measurable_const.mul h.meas, mul_nonneg (abs_nonneg _) h.hC, h.hc, fun ω => by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.bd ω) (abs_nonneg _)⟩

lemma EG.of_OB {C : ℝ} {φ : Branch M r → ℝ} (h : OB C φ) : EG C 0 φ :=
  ⟨h.meas, h.nonneg 0, le_rfl, fun ω => by simpa using h.bd ω⟩

lemma EGf.add {φ ψ : Branch M r → ℝ} (h : EGf φ) (h' : EGf ψ) : EGf fun ω => φ ω + ψ ω := by
  obtain ⟨C, c, h⟩ := h; obtain ⟨C', c', h'⟩ := h'; exact ⟨_, _, h.add' h'⟩

lemma EGf.mul {φ ψ : Branch M r → ℝ} (h : EGf φ) (h' : EGf ψ) : EGf fun ω => φ ω * ψ ω := by
  obtain ⟨C, c, h⟩ := h; obtain ⟨C', c', h'⟩ := h'; exact ⟨_, _, h.mul' h'⟩

lemma EGf.const_mul {φ : Branch M r → ℝ} (h : EGf φ) (a : ℝ) : EGf fun ω => a * φ ω := by
  obtain ⟨C, c, h⟩ := h; exact ⟨_, _, h.const_mul' a⟩

lemma EGf.of_OB {C : ℝ} {φ : Branch M r → ℝ} (h : OB C φ) : EGf φ := ⟨_, _, EG.of_OB h⟩

lemma EGf.const (a : ℝ) : EGf (M := M) (r := r) fun _ => a := EGf.of_OB (OB.const a)

lemma EGf.sub {φ ψ : Branch M r → ℝ} (h : EGf φ) (h' : EGf ψ) : EGf fun ω => φ ω - ψ ω := by
  have := h.add (h'.const_mul (-1)); simpa [sub_eq_add_neg] using this

lemma EGf.sum {ι : Type*} (I : Finset ι) {φ : ι → Branch M r → ℝ} (h : ∀ i ∈ I, EGf (φ i)) :
    EGf fun ω => ∑ i ∈ I, φ i ω := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using EGf.const (M := M) (r := r) 0
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a I)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma EGf.meas {φ : Branch M r → ℝ} (h : EGf φ) : Measurable φ := by obtain ⟨C, c, h⟩ := h; exact h.meas

lemma EGf.congr {φ ψ : Branch M r → ℝ} (h : EGf φ) (e : ∀ ω, φ ω = ψ ω) : EGf ψ := by
  have : φ = ψ := funext e
  rwa [← this]

lemma sum_norm_spl_le (ω ω' : Branch M r) (l : ℕ) : ∑ i, ‖spl ω ω' l i‖ ≤ ∑ i, ‖ω i‖ + ∑ i, ‖ω' i‖ := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : (i : ℕ) ≤ l <;> simp [spl, h]

lemma EG.comp_spl {C c : ℝ} {φ : Branch M r → ℝ} (h : EG C c φ) (ω : Branch M r) (l : ℕ) :
    EG (C * exp (c * ∑ i, ‖ω i‖)) c fun ω' => φ (spl ω ω' l) :=
  ⟨h.meas.comp (measurable_spl_left ω l), mul_nonneg h.hC (exp_pos _).le, h.hc, fun ω' => by
    refine (h.bd _).trans ?_
    rw [mul_assoc, ← exp_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_norm_spl_le ω ω' l) h.hc)) h.hC⟩

lemma EG.exp_lip {G : Branch M r → ℝ} {K : ℝ} (hK : 0 ≤ K) (hG : LipB K G) : EG (exp |G 0|) K fun ω => exp (G ω) :=
  ⟨(continuous_exp.comp hG.continuous).measurable, (exp_pos _).le, hK, fun ω => by
    rw [abs_of_pos (exp_pos _), ← exp_add]
    exact exp_le_exp.2 ((le_abs_self _).trans (hG.abs_le ω))⟩

variable {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {L : Branch M r → ℝ} (hL : LipB K L)
include hK hP hL

/-- The integrand of `dcond` is integrable for functions of exponential growth. -/
lemma dcond_int {φ : Branch M r → ℝ} (hφ : EGf φ) (a : ℕ) (ω : Branch M r) :
    Integrable (fun ω' => (∏ i ∈ Ioc a r, Wt P L i (spl ω ω' a)) * φ (spl ω ω' a)) (brLaw P r) := by
  obtain ⟨C, c, hφ⟩ := hφ
  simp only [prod_Wt]
  have hG := (lgW_lip hK hP hL (Ioc_sub a r)).spl (KW_nonneg hK) ω a
  exact ((EG.exp_lip (KW_nonneg hK) hG).mul' (hφ.comp_spl ω a)).integrable hP

lemma dcond_add {φ ψ : Branch M r → ℝ} (hφ : EGf φ) (hψ : EGf ψ) (a : ℕ) (ω : Branch M r) :
    dcond P L a (fun ω => φ ω + ψ ω) ω = dcond P L a φ ω + dcond P L a ψ ω := by
  simp only [dcond, mul_add]
  exact integral_add (dcond_int hK hP hL hφ a ω) (dcond_int hK hP hL hψ a ω)

lemma dcond_const_mul (φ : Branch M r → ℝ) (c : ℝ) (a : ℕ) (ω : Branch M r) :
    dcond P L a (fun ω => c * φ ω) ω = c * dcond P L a φ ω := by
  simp only [dcond, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω' => by dsimp only; ring)

lemma dcond_sub {φ ψ : Branch M r → ℝ} (hφ : EGf φ) (hψ : EGf ψ) (a : ℕ) (ω : Branch M r) :
    dcond P L a (fun ω => φ ω - ψ ω) ω = dcond P L a φ ω - dcond P L a ψ ω := by
  have := dcond_add hK hP hL hφ (hψ.const_mul (-1)) a ω
  rw [dcond_const_mul hK hP hL] at this
  simpa [sub_eq_add_neg] using this

lemma dcond_sum {ι : Type*} (I : Finset ι) {φ : ι → Branch M r → ℝ} (hφ : ∀ i ∈ I, EGf (φ i)) (a : ℕ)
    (ω : Branch M r) : dcond P L a (fun ω => ∑ i ∈ I, φ i ω) ω = ∑ i ∈ I, dcond P L a (φ i) ω := by
  simp only [dcond, Finset.mul_sum]
  exact integral_finsetSum _ fun i hi => dcond_int hK hP hL (hφ i hi) a ω

lemma dcond_nonneg' {φ : Branch M r → ℝ} (h0 : ∀ ω, 0 ≤ φ ω) (a : ℕ) (ω : Branch M r) : 0 ≤ dcond P L a φ ω :=
  integral_nonneg fun ω' => mul_nonneg (by rw [prod_Wt]; exact (exp_pos _).le) (h0 _)

lemma dcond_mono' {φ ψ : Branch M r → ℝ} (hφ : EGf φ) (hψ : EGf ψ) (hle : ∀ ω, φ ω ≤ ψ ω) (a : ℕ)
    (ω : Branch M r) : dcond P L a φ ω ≤ dcond P L a ψ ω := by
  have := dcond_nonneg' hK hP hL (φ := fun ω => ψ ω - φ ω) (fun ω => sub_nonneg.2 (hle ω)) a ω
  rw [dcond_sub hK hP hL hψ hφ] at this
  linarith

lemma dcond_congr {φ ψ : Branch M r → ℝ} (h : ∀ ω, φ ω = ψ ω) (a : ℕ) (ω : Branch M r) :
    dcond P L a φ ω = dcond P L a ψ ω := by
  rw [show φ = ψ from funext h]

/-- `Ẽ[Φ | 𝒢_a] = Ẽ[W_{a+1}⋯W_i Ẽ[Φ | 𝒢_i] | 𝒢_a]` for `a ≤ i ≤ r`. -/
lemma dcond_split {Φ : Branch M r → ℝ} (hΦ : EGf Φ) {a i : ℕ} (hai : a ≤ i) (hi : i ≤ r) (ω : Branch M r) :
    dcond P L a Φ ω = ∫ ω', exp (lgW P L (Ioc a i) (spl ω ω' a)) * dcond P L i Φ (spl ω ω' a) ∂brLaw P r := by
  rw [dcond, integral_spl hP i (dcond_int hK hP hL hΦ a ω)]
  refine integral_congr_ae (Eventually.of_forall fun ω₁ => ?_)
  simp only [dcond]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω₂ => ?_)
  have hs : spl ω (spl ω₁ ω₂ i) a = spl (spl ω ω₁ a) ω₂ i := by
    funext j
    by_cases h1 : (j : ℕ) ≤ a
    · simp [spl, h1, h1.trans hai]
    · by_cases h2 : (j : ℕ) ≤ i <;> simp [spl, h1, h2]
  have hun : Ioc a r = Ioc a i ∪ Ioc i r := by ext j; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdis : Disjoint (Ioc a i) (Ioc i r) := Finset.disjoint_left.2 fun j h1 h2 => by
    have := Finset.mem_Ioc.1 h1; have := Finset.mem_Ioc.1 h2; omega
  dsimp only
  rw [hs, hun, Finset.prod_union hdis, prod_Wt (I := Ioc a i),
    (lgW_upTo L (I := Ioc a i) (l := i) (fun j hj => by
      have := Finset.mem_Ioc.1 hj; exact ⟨by omega, this.2⟩) hi).spl, mul_assoc]

/-- **Tower property** with a factor of exponential growth: for `a ≤ i ≤ r`, `ψ` depending on `𝒢_i` only, and `φ`
bounded, `Ẽ[ψ Ẽ[φ | 𝒢_i] | 𝒢_a] = Ẽ[ψ φ | 𝒢_a]`. -/
lemma dcond_tower {a i : ℕ} {φ ψ : Branch M r → ℝ} (hψ : EGf ψ) (hψi : UpTo i ψ) (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ ω, |φ ω| ≤ C) (hai : a ≤ i) (hi : i ≤ r) (ω : Branch M r) :
    dcond P L a (fun ω => ψ ω * dcond P L i φ ω) ω = dcond P L a (fun ω => ψ ω * φ ω) ω := by
  have hd : EGf (dcond P L i φ) :=
    EGf.of_OB (C := C) ⟨dcond_measurable hK hP hL hφ i, dcond_bdd hK hP hL hφ hC hi⟩
  have hφ' : EGf φ := EGf.of_OB (C := C) ⟨hφ, hC⟩
  rw [dcond_split hK hP hL (hψ.mul hd) hai hi, dcond_split hK hP hL (hψ.mul hφ') hai hi]
  refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
  dsimp only
  have h1 : dcond P L i (dcond P L i φ) (spl ω ω' a) = dcond P L i φ (spl ω ω' a) := by
    have := dcond_of_upTo_mul (P := P) (L := L) (φ := fun _ => 1) (dcond_upTo (P := P) (L := L) φ i) (spl ω ω' a)
    simpa only [mul_one, dcond_one hK hP hL hi _ 1] using this
  rw [dcond_of_upTo_mul hψi, dcond_of_upTo_mul hψi, h1]

/-- `Ẽ[Ẽ[φ | 𝒢_i] | 𝒢_a] = Ẽ[φ | 𝒢_a]`. -/
lemma dcond_dcond {φ : Branch M r → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) {a i : ℕ} (hai : a ≤ i)
    (hi : i ≤ r) (ω : Branch M r) : dcond P L a (dcond P L i φ) ω = dcond P L a φ ω := by
  have := dcond_tower hK hP hL (ψ := fun _ => 1) (EGf.const 1) (fun _ _ _ => rfl) hφ hC hai hi ω
  simpa only [one_mul] using this

/-- Cauchy–Schwarz given `𝒢_a`. -/
lemma dcond_cs {f g : Branch M r → ℝ} (hf : EGf f) (hg : EGf g) (a : ℕ) (hl : a ≤ r) (ω : Branch M r) :
    dcond P L a (fun ω => f ω * g ω) ω ^ 2 ≤
      dcond P L a (fun ω => f ω ^ 2) ω * dcond P L a (fun ω => g ω ^ 2) ω := by
  set A := dcond P L a (fun ω => f ω ^ 2) ω
  set B := dcond P L a (fun ω => f ω * g ω) ω
  set D := dcond P L a (fun ω => g ω ^ 2) ω
  have hq : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * D := fun t => by
    have h0 := dcond_nonneg' hK hP hL (φ := fun ω => (f ω - t * g ω) ^ 2) (fun _ => sq_nonneg _) a ω
    have e : (fun ω => (f ω - t * g ω) ^ 2) = fun ω => (f ω ^ 2 + (-2 * t) * (f ω * g ω)) + t ^ 2 * g ω ^ 2 := by
      funext ω; ring
    have hff : EGf fun ω => f ω ^ 2 := (hf.mul hf).congr fun ω => by ring
    have hgg : EGf fun ω => g ω ^ 2 := (hg.mul hg).congr fun ω => by ring
    rw [e, dcond_add hK hP hL (hff.add ((hf.mul hg).const_mul _)) (hgg.const_mul _),
      dcond_add hK hP hL hff ((hf.mul hg).const_mul _), dcond_const_mul hK hP hL, dcond_const_mul hK hP hL] at h0
    linarith
  have hA : 0 ≤ A := dcond_nonneg' hK hP hL (fun _ => sq_nonneg _) a ω
  have hD : 0 ≤ D := dcond_nonneg' hK hP hL (fun _ => sq_nonneg _) a ω
  rcases hD.lt_or_eq with hD | hD
  · have := hq (B / D)
    have e : A - 2 * (B / D) * B + (B / D) ^ 2 * D = A - B ^ 2 / D := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hD] at this
    linarith
  · have hB : B = 0 := by
      by_contra hB
      have := hq ((A + 1) / (2 * B))
      rw [← hD] at this
      have e : A - 2 * ((A + 1) / (2 * B)) * B + ((A + 1) / (2 * B)) ^ 2 * 0 = -1 := by field_simp; ring
      linarith
    rw [hB, ← hD]; simp

end CondEG

/-! ### Integration by parts for the second moments of a mark -/

section IbpTwo

variable {M S : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] {r : ℕ} {P : ℕ → Measure M}
  {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0)
include h hP hπ₀

/-- `∂ log(W_{a+1}⋯W_r)` along the mark of depth `j > a`: `⟨∂H⟩ − δ Σ_{i ≥ j} Ẽ[⟨∂H⟩ | 𝒢_i]`. -/
def R1 (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (j : ℕ) (H' : Branch M r × S → ℝ)
    (ω : Branch M r) : ℝ :=
  av π₀ H H' ω - dl r * ∑ i ∈ Icc j r, dcond P (lfE π₀ H) i (av π₀ H H') ω

lemma av_one (ω : Branch M r) : av π₀ H (fun _ => 1) ω = 1 := by
  have := tilted_prob hπ₀ h.int ω
  simp [av]

lemma R1_OB {H' : Branch M r × S → ℝ} {D : ℝ} (hD : OB D H') (j : ℕ) :
    OB (D + |dl r| * ∑ i ∈ Icc j r, D) (R1 P π₀ H j H') := by
  have h1 := hD.av h hπ₀
  have h2 : ∀ i ∈ Icc j r, OB D (dcond P (lfE π₀ H) i (av π₀ H H')) := fun i hi =>
    h.condB_OB hP hπ₀ (Finset.mem_Icc.1 hi).2 hD
  have := h1.add (((OB.sum _ h2).const_mul (dl r)).const_mul (-1))
  have e : R1 P π₀ H j H' = fun ω => av π₀ H H' ω + -1 * (dl r * ∑ i ∈ Icc j r, dcond P (lfE π₀ H) i (av π₀ H H') ω) := by
    funext ω; simp only [R1]; ring
  rw [e]
  convert this using 1
  simp

/-- **Integration by parts for a product of two linear functionals of the mark of depth `j > a`**:
`Ẽ[g(ω_j) g'(ω_j) | 𝒢_a] = ∂_v g' + Ẽ[g'(ω_j) R1 | 𝒢_a]`. -/
theorem ibp_second (j : Fin (r + 1)) (v : M) {H' : Branch M r × S → ℝ} (hH' : DirD j v (fun x => H x.1 x.2) H')
    {D : ℝ} (hD : OB D H') {g g' : M → ℝ} (hv : IbpDir (P j) g v) (hg'c : Continuous g') (hg'le : ∀ z, |g' z| ≤ ‖z‖)
    {c : ℝ} (hg'v : ∀ z (s : ℝ), g' (z + s • v) = g' z + s * c) {a : ℕ} (haj : a < (j : ℕ)) (ω : Branch M r) :
    dcond P (lfE π₀ H) a (fun η => g (η j) * g' (η j)) ω =
      c + dcond P (lfE π₀ H) a (fun η => g' (η j) * R1 P π₀ H j H' η) ω := by
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  set L := lfE π₀ H
  have hG := (lgW_lip hK hP hL (Ioc_sub a r)).spl (KW_nonneg hK) ω a
  set G : Branch M r → ℝ := fun ω' => lgW P L (Ioc a r) (spl ω ω' a)
  obtain ⟨E, hE⟩ : ∃ E, OB E (R1 P π₀ H j H') := ⟨_, R1_OB h hP hπ₀ hD j⟩
  have hR : OB E fun ω' => R1 P π₀ H j H' (spl ω ω' a) :=
    ⟨hE.1.comp (measurable_spl_left ω a), fun ω' => hE.2 _⟩
  have hspj : ∀ ω' : Branch M r, spl ω ω' a j = ω' j := fun ω' => by simp [spl, Nat.not_le.2 haj]
  -- the function and its derivative
  have hΦ := (EG.exp_lip (KW_nonneg hK) hG).mul_coord hg'c hg'le j
  have hΦ'a := (EG.of_lip (KW_nonneg hK) hG hR).mul_coord hg'c hg'le j
  have hΦ'b := (EG.exp_lip (KW_nonneg hK) hG).const_mul' c
  have hΦ' := hΦ'a.add' hΦ'b
  have hd : ∀ ω', HasDerivAt (fun s => g' (sh j v s ω' j) * exp (G (sh j v s ω')))
      (g' (ω' j) * (exp (G ω') * R1 P π₀ H j H' (spl ω ω' a)) + c * exp (G ω')) 0 := fun ω' => by
    have hw := hasDerivAt_weight h hP hπ₀ j v hH' (u := fun _ => 1) (u' := fun _ => 0) (OB.const 1) (OB.const 0) hD
      (fun _ _ => hasDerivAt_const _ _) (I := Ioc a r) (spl ω ω' a)
      (hasDerivAt_lgW_sub h hP hπ₀ j v hH' haj (spl ω ω' a))
    simp only [av_one h hP hπ₀, mul_one] at hw
    have e1 : ibpR P π₀ H j H' (fun _ => 1) (fun _ => 0) (spl ω ω' a) = R1 P π₀ H j H' (spl ω ω' a) := by
      simp only [ibpR, R1, av_one h hP hπ₀, zero_add, one_mul]
    rw [e1] at hw
    have hw' : HasDerivAt (fun s => exp (G (sh j v s ω'))) (exp (G ω') * R1 P π₀ H j H' (spl ω ω' a)) 0 := by
      refine hw.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [G, spl_sh j v haj, L]
    have hg : HasDerivAt (fun s : ℝ => g' (sh j v s ω' j)) c 0 := by
      have : (fun s : ℝ => g' (sh j v s ω' j)) = fun s => g' (ω' j) + s * c := by
        funext s; simp [sh, hg'v]
      rw [this]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (g' (ω' j))
    have := hg.mul hw'
    simp only [sh_zero] at this
    convert this using 1; ring
  have key := coord_ibp hP j hv hΦ hΦ' hd
  -- identify both sides
  have lhs : dcond P L a (fun η => g (η j) * g' (η j)) ω = ∫ ω', g (ω' j) * (g' (ω' j) * exp (G ω')) ∂brLaw P r := by
    simp only [dcond, prod_Wt, hspj]
    exact integral_congr_ae (Eventually.of_forall fun ω' => by dsimp only [G]; ring)
  have i1 : Integrable (fun ω' => g' (ω' j) * (exp (G ω') * R1 P π₀ H j H' (spl ω ω' a))) (brLaw P r) :=
    hΦ'a.integrable hP
  have i2 : Integrable (fun ω' => c * exp (G ω')) (brLaw P r) := hΦ'b.integrable hP
  have hm : ∫ ω', exp (G ω') ∂brLaw P r = 1 := mass_one hK hP hL ω a r (by omega) le_rfl
  rw [lhs, key, integral_add i1 i2, integral_const_mul, hm, mul_one, add_comm]
  congr 1
  simp only [dcond, prod_Wt, hspj]
  exact integral_congr_ae (Eventually.of_forall fun ω' => by dsimp only [G]; ring)

end IbpTwo

/-! ### Conditional means, covariances, and the matrices `H_l` -/

section Core

variable {M S ι : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] [Fintype ι] [DecidableEq ι] {r : ℕ} {P : ℕ → Measure M}
  {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]

/-- `M_l = Ẽ[s | 𝒢_l]`. -/
def Mv (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (sv : ι → Branch M r × S → ℝ) (l : ℕ) (α : ι) :
    Branch M r → ℝ := condB P π₀ H l (sv α)

/-- `Ẽ[s sᵀ | 𝒢_l]`. -/
def Qv (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (sv : ι → Branch M r × S → ℝ) (l : ℕ)
    (α β : ι) : Branch M r → ℝ := condB P π₀ H l fun x => sv α x * sv β x

/-- `C_l = Cov(s | 𝒢_l)`. -/
def Cm (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (sv : ι → Branch M r × S → ℝ) (l : ℕ)
    (ω : Branch M r) : ι → ι → ℝ :=
  fun α β => Qv P π₀ H sv l α β ω - Mv P π₀ H sv l α ω * Mv P π₀ H sv l β ω

/-- `Ẽ[M_i M_iᵀ | 𝒢_a]`. -/
def MMv (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (sv : ι → Branch M r × S → ℝ) (a i : ℕ)
    (α β : ι) : Branch M r → ℝ :=
  dcond P (lfE π₀ H) a fun η => Mv P π₀ H sv i α η * Mv P π₀ H sv i β η

/-- `H_a = Ẽ[s sᵀ | 𝒢_a] − δ Σ_{i > a} Ẽ[M_i M_iᵀ | 𝒢_a] − ζ_{a+1} M_a M_aᵀ`, the Hessian of the recursion. -/
def Hm (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (sv : ι → Branch M r × S → ℝ) (a : ℕ)
    (ω : Branch M r) : ι → ι → ℝ :=
  fun α β => Qv P π₀ H sv a α β ω - dl r * ∑ i ∈ Ioc a r, MMv P π₀ H sv a i α β ω -
    zt r (a + 1) * (Mv P π₀ H sv a α ω * Mv P π₀ H sv a β ω)

/-- The quadratic form `wᵀXw`. -/
def qf (X : ι → ι → ℝ) (w : ι → ℝ) : ℝ := ∑ α, ∑ β, w α * X α β * w β

lemma zt_succ_add (r a : ℕ) (ha : a ≤ r) : dl r * ((r : ℝ) - a) + zt r (a + 1) = 1 := by
  simp only [zt, dl]; push_cast; field_simp; ring

lemma card_Ioc_cast (a r : ℕ) (ha : a ≤ r) : ((Ioc a r).card : ℝ) = (r : ℝ) - a := by
  rw [Nat.card_Ioc, Nat.cast_sub ha]

variable (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {sv : ι → Branch M r × S → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hsm : ∀ α, Measurable (sv α)) (hsB : ∀ x, ∑ α, sv α x ^ 2 ≤ B)
include h hP hπ₀ hB hsm hsB

lemma sv_OB (α : ι) : OB √B (sv α) :=
  ⟨hsm α, fun x => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun β => sv β x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ α)).trans (hsB x))⟩

lemma svv_OB (α β : ι) : OB B fun x => sv α x * sv β x := by
  have := (sv_OB h hP hπ₀ hB hsm hsB α).mul (sv_OB h hP hπ₀ hB hsm hsB β)
  rwa [Real.mul_self_sqrt hB] at this

lemma fw_OB (w : ι → ℝ) : OB (∑ α, |w α| * √B) fun x => ∑ α, w α * sv α x :=
  OB.sum _ fun α _ => (sv_OB h hP hπ₀ hB hsm hsB α).const_mul (w α)

lemma fw_sq_le (w : ι → ℝ) (x : Branch M r × S) : (∑ α, w α * sv α x) ^ 2 ≤ (∑ α, w α ^ 2) * B := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hsB x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma Mv_OB {l : ℕ} (hl : l ≤ r) (α : ι) : OB √B (Mv P π₀ H sv l α) :=
  h.condB_OB hP hπ₀ hl (sv_OB h hP hπ₀ hB hsm hsB α)

lemma Mv_upTo (l : ℕ) (α : ι) : UpTo l (Mv P π₀ H sv l α) := dcond_upTo (P := P) (L := lfE π₀ H) (av π₀ H (sv α)) l

lemma condB_fw (l : ℕ) (w : ι → ℝ) (ω : Branch M r) :
    condB P π₀ H l (fun x => ∑ α, w α * sv α x) ω = ∑ α, w α * Mv P π₀ H sv l α ω :=
  condB_sum h.hK hP hπ₀ h.int (h.lfE_lip hπ₀) univ w (g := sv) (fun α _ => (sv_OB h hP hπ₀ hB hsm hsB α).nice h) l ω

lemma condB_fw2 (l : ℕ) (w : ι → ℝ) (ω : Branch M r) :
    condB P π₀ H l (fun x => (∑ α, w α * sv α x) ^ 2) ω = ∑ α, ∑ β, w α * Qv P π₀ H sv l α β ω * w β := by
  have e : (fun x => (∑ α, w α * sv α x) ^ 2) = fun x => ∑ p ∈ (univ : Finset ι) ×ˢ (univ : Finset ι),
      (w p.1 * w p.2) * (sv p.1 x * sv p.2 x) := by
    funext x; rw [pow_two, Finset.sum_mul_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [e, condB_sum h.hK hP hπ₀ h.int (h.lfE_lip hπ₀) ((univ : Finset ι) ×ˢ (univ : Finset ι)) (fun p => w p.1 * w p.2)
    (g := fun p x => sv p.1 x * sv p.2 x) (fun p _ => (svv_OB h hP hπ₀ hB hsm hsB p.1 p.2).nice h) l ω,
    Finset.sum_product]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by simp only [Qv]; ring

/-- Jensen given `𝒢_l` for a leaf observable: `Ẽ[⟨f⟩ | 𝒢_l]² ≤ Ẽ[⟨f²⟩ | 𝒢_l]`. -/
lemma condB_sq_le {C : ℝ} {f : Branch M r × S → ℝ} (hf : OB C f) {l : ℕ} (hl : l ≤ r) (ω : Branch M r) :
    condB P π₀ H l f ω ^ 2 ≤ condB P π₀ H l (fun x => f x ^ 2) ω := by
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have ha := hf.av h hπ₀
  have h1 := dcond_cs hK hP hL (f := av π₀ H f) (g := fun _ => 1) (EGf.of_OB ha) (EGf.const 1) l hl ω
  simp only [mul_one, one_pow, dcond_one hK hP hL hl] at h1
  refine h1.trans ?_
  have hf2 : OB (C * C) fun x => f x ^ 2 := by
    have := hf.mul hf; simpa [pow_two] using this
  refine dcond_mono' hK hP hL (EGf.of_OB (ha.mul ha) |>.congr fun ω => by ring) (EGf.of_OB (hf2.av h hπ₀))
    (fun η => ?_) l ω
  have := av_sq_le hπ₀ h.int (hf.nice h) η
  simpa [av] using this

/-- `Ẽ[Ẽ[g | 𝒢_i]² | 𝒢_a]` lies between `Ẽ[g | 𝒢_a]²` and `Ẽ[⟨g²⟩ | 𝒢_a]`, for `a ≤ i ≤ r`. -/
lemma condB_sq_between {C : ℝ} {f : Branch M r × S → ℝ} (hf : OB C f) {a i : ℕ} (hai : a ≤ i) (hi : i ≤ r)
    (ω : Branch M r) :
    condB P π₀ H a f ω ^ 2 ≤ dcond P (lfE π₀ H) a (fun η => condB P π₀ H i f η ^ 2) ω ∧
      dcond P (lfE π₀ H) a (fun η => condB P π₀ H i f η ^ 2) ω ≤ condB P π₀ H a (fun x => f x ^ 2) ω := by
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have ha := hf.av h hπ₀
  have hc := h.condB_OB hP hπ₀ hi hf
  have hf2 : OB (C * C) fun x => f x ^ 2 := by
    have := hf.mul hf; simpa [pow_two] using this
  constructor
  · have h1 := dcond_cs hK hP hL (f := condB P π₀ H i f) (g := fun _ => 1) (EGf.of_OB hc) (EGf.const 1) a
      (hai.trans hi) ω
    simp only [mul_one, one_pow, dcond_one hK hP hL (hai.trans hi)] at h1
    have e : dcond P (lfE π₀ H) a (condB P π₀ H i f) ω = condB P π₀ H a f ω :=
      dcond_dcond hK hP hL ha.1 ha.2 hai hi ω
    rw [e] at h1
    exact h1
  · have e : condB P π₀ H a (fun x => f x ^ 2) ω =
        dcond P (lfE π₀ H) a (condB P π₀ H i fun x => f x ^ 2) ω :=
      (dcond_dcond hK hP hL (hf2.av h hπ₀).1 (hf2.av h hπ₀).2 hai hi ω).symm
    rw [e]
    exact dcond_mono' hK hP hL (EGf.of_OB (hc.mul hc) |>.congr fun ω => by ring)
      (EGf.of_OB (h.condB_OB hP hπ₀ hi hf2)) (fun η => condB_sq_le h hP hπ₀ hB hsm hsB hf hi η) a ω

lemma qf_MMv {a i : ℕ} (hai : a ≤ i) (hi : i ≤ r) (w : ι → ℝ) (ω : Branch M r) :
    ∑ α, ∑ β, w α * MMv P π₀ H sv a i α β ω * w β =
      dcond P (lfE π₀ H) a (fun η => condB P π₀ H i (fun x => ∑ α, w α * sv α x) η ^ 2) ω := by
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have hM := fun α => Mv_OB h hP hπ₀ hB hsm hsB hi α (P := P)
  have e : (fun η => condB P π₀ H i (fun x => ∑ α, w α * sv α x) η ^ 2) = fun η => ∑ α, ∑ β,
      (w α * w β) * (Mv P π₀ H sv i α η * Mv P π₀ H sv i β η) := by
    funext η; rw [condB_fw h hP hπ₀ hB hsm hsB, pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by simp only [Mv]; ring
  rw [e, dcond_sum hK hP hL _ (fun α _ => EGf.sum _ fun β _ => (EGf.of_OB ((hM α).mul (hM β))).const_mul _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [dcond_sum hK hP hL _ (fun β _ => (EGf.of_OB ((hM α).mul (hM β))).const_mul _)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [dcond_const_mul hK hP hL]; simp only [MMv]; ring

set_option maxHeartbeats 1000000 in
/-- **Jensen bounds**: `ζ_{a+1} C_a ⪯ H_a ⪯ C_a`, `0 ⪯ C_a` and `wᵀC_a w ≤ |w|² B`. -/
theorem Hm_bounds {a : ℕ} (ha : a ≤ r) (w : ι → ℝ) (ω : Branch M r) :
    zt r (a + 1) * qf (Cm P π₀ H sv a ω) w ≤ qf (Hm P π₀ H sv a ω) w ∧
      qf (Hm P π₀ H sv a ω) w ≤ qf (Cm P π₀ H sv a ω) w ∧
      0 ≤ qf (Cm P π₀ H sv a ω) w ∧ qf (Cm P π₀ H sv a ω) w ≤ (∑ α, w α ^ 2) * B := by
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  set fw : Branch M r × S → ℝ := fun x => ∑ α, w α * sv α x
  have hfw := fw_OB h hP hπ₀ hB hsm hsB w
  set Qf := condB P π₀ H a (fun x => fw x ^ 2) ω
  set m := condB P π₀ H a fw ω
  have hQf : Qf = ∑ α, ∑ β, w α * Qv P π₀ H sv a α β ω * w β := condB_fw2 h hP hπ₀ hB hsm hsB a w ω
  have hm : m = ∑ α, w α * Mv P π₀ H sv a α ω := condB_fw h hP hπ₀ hB hsm hsB a w ω
  have hqC : qf (Cm P π₀ H sv a ω) w = Qf - m ^ 2 := by
    rw [hQf, hm, pow_two, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    simp only [qf, Cm, Matrix.of_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  set X : ℕ → ℝ := fun i => dcond P (lfE π₀ H) a (fun η => condB P π₀ H i fw η ^ 2) ω
  have hqH : qf (Hm P π₀ H sv a ω) w = Qf - dl r * ∑ i ∈ Ioc a r, X i - zt r (a + 1) * m ^ 2 := by
    have e1 : ∀ i ∈ Ioc a r, X i = ∑ α, ∑ β, w α * MMv P π₀ H sv a i α β ω * w β := fun i hi =>
      (qf_MMv h hP hπ₀ hB hsm hsB (Finset.mem_Ioc.1 hi).1.le (Finset.mem_Ioc.1 hi).2 w ω).symm
    rw [Finset.sum_congr rfl e1, hQf, hm, pow_two, Finset.sum_mul_sum]
    simp only [qf, Hm, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm (s := Ioc a r)]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm (s := Ioc a r)]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_sub, mul_sub, sub_mul, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  have hX : ∀ i ∈ Ioc a r, m ^ 2 ≤ X i ∧ X i ≤ Qf := fun i hi =>
    condB_sq_between h hP hπ₀ hB hsm hsB hfw (Finset.mem_Ioc.1 hi).1.le (Finset.mem_Ioc.1 hi).2 ω
  have hmQ : m ^ 2 ≤ Qf := condB_sq_le h hP hπ₀ hB hsm hsB hfw ha ω
  have hsum1 : dl r * ((r : ℝ) - a) * m ^ 2 ≤ dl r * ∑ i ∈ Ioc a r, X i := by
    rw [mul_assoc, ← card_Ioc_cast a r ha, ← nsmul_eq_mul, ← Finset.sum_const]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => (hX i hi).1) (dl_pos r).le
  have hsum2 : dl r * ∑ i ∈ Ioc a r, X i ≤ dl r * ((r : ℝ) - a) * Qf := by
    rw [mul_assoc, ← card_Ioc_cast a r ha, ← nsmul_eq_mul, ← Finset.sum_const]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => (hX i hi).2) (dl_pos r).le
  have hz := zt_succ_add r a ha
  have hQB : Qf ≤ (∑ α, w α ^ 2) * B := by
    have hf2 : OB ((∑ α, |w α| * √B) * (∑ α, |w α| * √B)) fun x => fw x ^ 2 := by
      have := hfw.mul hfw; simpa [pow_two] using this
    have hpt : ∀ η, av π₀ H (fun x => fw x ^ 2) η ≤ (∑ α, w α ^ 2) * B := fun η => by
      haveI := tilted_prob hπ₀ h.int η
      calc av π₀ H (fun x => fw x ^ 2) η ≤ ∫ _, (∑ α, w α ^ 2) * B ∂(π₀.tilted (H η)) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
              (Eventually.of_forall fun s => fw_sq_le h hP hπ₀ hB hsm hsB w (η, s))
        _ = _ := by simp
    have h1 := dcond_mono' hK hP hL (EGf.of_OB (hf2.av h hπ₀)) (EGf.const ((∑ α, w α ^ 2) * B)) hpt a ω
    rw [dcond_one hK hP hL ha ω] at h1
    exact (le_of_eq (condB_eq a _ ω)).trans h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hqC, hqH]; nlinarith [zt_nonneg r (a + 1)]
  · rw [hqC, hqH]; nlinarith
  · rw [hqC]; linarith
  · rw [hqC]; nlinarith [sq_nonneg m]

end Core

lemma EGf.coord {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {r : ℕ} {g : M → ℝ} (hg : Continuous g) (hle : ∀ z, |g z| ≤ ‖z‖) (j : Fin (r + 1)) :
    EGf fun ω : Branch M r => g (ω j) :=
  EGf.congr (φ := fun ω => g (ω j) * 1) ⟨_, _, (EG.of_OB (OB.const (X := Branch M r) 1)).mul_coord hg hle j⟩
    fun ω => mul_one _

lemma upTo_coord {M : Type*} {r : ℕ} {g : M → ℝ} (j : Fin (r + 1)) {i : ℕ} (hji : (j : ℕ) ≤ i) :
    UpTo i fun ω : Branch M r => g (ω j) := fun ω ω' h => by show g (ω j) = g (ω' j); rw [h j hji]

lemma Icc_succ_eq_Ioc (a r : ℕ) : Icc (a + 1) r = Ioc a r := by ext i; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

/-! ### Integration by parts in the retained field -/

section CoreIbp

variable {M S ι : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] [Fintype ι] [DecidableEq ι] {r : ℕ} {P : ℕ → Measure M}
  {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]

/-- `∂H` in the direction of the coordinate `α` of the field at depth `j`: `(T̃_j s)_α`. -/
def Hp (Tt : ℕ → ι → ι → ℝ) (sv : ι → Branch M r × S → ℝ) (j : ℕ) (α : ι) : Branch M r × S → ℝ :=
  fun x => ∑ γ, Tt j α γ * sv γ x

variable (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {sv : ι → Branch M r × S → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hsm : ∀ α, Measurable (sv α)) (hsB : ∀ x, ∑ α, sv α x ^ 2 ≤ B)
  {v : ℕ → ι → M} {gl : ℕ → ι → M → ℝ} {Tt : ℕ → ι → ι → ℝ}
  (hv : ∀ (j : Fin (r + 1)), 1 ≤ (j : ℕ) → ∀ α, IbpDir (P j) (gl j α) (v j α))
  (hglc : ∀ j γ, Continuous (gl j γ)) (hglle : ∀ j γ z, |gl j γ z| ≤ ‖z‖)
  (hglv : ∀ j γ α z (s : ℝ), gl j γ (z + s • v j α) = gl j γ z + s * (if γ = α then 1 else 0))
  (hHd : ∀ (j : Fin (r + 1)), 1 ≤ (j : ℕ) → ∀ α, DirD j (v j α) (fun x => H x.1 x.2) (Hp Tt sv j α))
  (hsd : ∀ (j : Fin (r + 1)), 1 ≤ (j : ℕ) → ∀ α γ, DirD j (v j α) (sv γ) fun _ => 0)
include h hP hπ₀ hB hsm hsB

lemma Hp_OB (j : ℕ) (α : ι) : OB (∑ γ, |Tt j α γ| * √B) (Hp Tt sv j α) :=
  OB.sum _ fun γ _ => (sv_OB h hP hπ₀ hB hsm hsB γ).const_mul _

lemma av_Hp (j : ℕ) (α : ι) (η : Branch M r) :
    av π₀ H (Hp Tt sv j α) η = ∑ γ, Tt j α γ * av π₀ H (sv γ) η :=
  av_sum hπ₀ h.int univ (Tt j α) (g := sv) (fun γ _ => (sv_OB h hP hπ₀ hB hsm hsB γ).nice h) η

lemma condB_Hp (l j : ℕ) (α : ι) (η : Branch M r) :
    condB P π₀ H l (Hp Tt sv j α) η = ∑ γ, Tt j α γ * Mv P π₀ H sv l γ η :=
  condB_sum h.hK hP hπ₀ h.int (h.lfE_lip hπ₀) univ (Tt j α) (g := sv)
    (fun γ _ => (sv_OB h hP hπ₀ hB hsm hsB γ).nice h) l η

/-- `Ẽ[ψ R1 | 𝒢_a] = ζ_{a+1} Ẽ[ψ⟨∂H⟩ | 𝒢_a]` for `ψ` depending on `𝒢_{a+1}` only. -/
lemma dcond_R1 {a : ℕ} (har : a < r) {ψ : Branch M r → ℝ} (hψ : EGf ψ) (hψu : UpTo (a + 1) ψ) (α : ι)
    (ω : Branch M r) :
    dcond P (lfE π₀ H) a (fun η => ψ η * R1 P π₀ H (a + 1) (Hp Tt sv (a + 1) α) η) ω =
      zt r (a + 1) * dcond P (lfE π₀ H) a (fun η => ψ η * av π₀ H (Hp Tt sv (a + 1) α) η) ω := by
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  set H' := Hp Tt sv (a + 1) α
  have hD := Hp_OB h hP hπ₀ hB hsm hsB (Tt := Tt) (a + 1) α
  have hav := hD.av h hπ₀
  have hc : ∀ i ∈ Icc (a + 1) r, OB _ (dcond P (lfE π₀ H) i (av π₀ H H')) := fun i hi =>
    h.condB_OB hP hπ₀ (Finset.mem_Icc.1 hi).2 hD
  have e : (fun η => ψ η * R1 P π₀ H (a + 1) H' η) = fun η => ψ η * av π₀ H H' η +
      (-(dl r)) * ∑ i ∈ Icc (a + 1) r, ψ η * dcond P (lfE π₀ H) i (av π₀ H H') η := by
    funext η
    have : ψ η * (dl r * ∑ i ∈ Icc (a + 1) r, dcond P (lfE π₀ H) i (av π₀ H H') η) =
        dl r * ∑ i ∈ Icc (a + 1) r, ψ η * dcond P (lfE π₀ H) i (av π₀ H H') η := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [R1]; rw [mul_sub, this]; ring
  have hE1 : EGf fun η => ψ η * av π₀ H H' η := hψ.mul (EGf.of_OB hav)
  have hE2 : ∀ i ∈ Icc (a + 1) r, EGf fun η => ψ η * dcond P (lfE π₀ H) i (av π₀ H H') η :=
    fun i hi => hψ.mul (EGf.of_OB (hc i hi))
  rw [e, dcond_add hK hP hL hE1 ((EGf.sum _ hE2).const_mul _), dcond_const_mul hK hP hL,
    dcond_sum hK hP hL _ hE2]
  have ht : ∀ i ∈ Icc (a + 1) r, dcond P (lfE π₀ H) a (fun η => ψ η * dcond P (lfE π₀ H) i (av π₀ H H') η) ω =
      dcond P (lfE π₀ H) a (fun η => ψ η * av π₀ H H' η) ω := fun i hi =>
    dcond_tower hK hP hL hψ (hψu.mono (Finset.mem_Icc.1 hi).1) hav.1 hav.2 (by have := Finset.mem_Icc.1 hi; omega)
      (Finset.mem_Icc.1 hi).2 ω
  rw [Finset.sum_congr rfl ht, Finset.sum_const, Icc_succ_eq_Ioc, nsmul_eq_mul, card_Ioc_cast a r har.le]
  have := zt_succ_add r a har.le
  linear_combination (-dcond P (lfE π₀ H) a (fun η => ψ η * av π₀ H H' η) ω) * this

include hv hglc hglle hglv hHd hsd

/-- The mean of the field coordinate given `𝒢_a`: `Ẽ[g_α | 𝒢_a] = ζ_{a+1} (T̃ M_a)_α`. -/
theorem ibp_mean {a : ℕ} (har : a < r) (α : ι) (ω : Branch M r) :
    dcond P (lfE π₀ H) a (fun η => gl (a + 1) α (η ⟨a + 1, by omega⟩)) ω =
      zt r (a + 1) * ∑ γ, Tt (a + 1) α γ * Mv P π₀ H sv a γ ω := by
  set j : Fin (r + 1) := ⟨a + 1, by omega⟩
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have hj1 : 1 ≤ (j : ℕ) := by simp [j]
  have key := ibp_dcond h hP hπ₀ j (v (a + 1) α) (hHd j hj1 α) (u := fun _ => 1) (u' := fun _ => 0) (OB.const 1)
    (OB.const 0) (Hp_OB h hP hπ₀ hB hsm hsB (a + 1) α) (fun _ _ => hasDerivAt_const _ _) (hv j hj1 α)
    (a := a) (by simp [j]) ω
  have e1 : (fun η => gl (a + 1) α (η j) * av π₀ H (fun _ => 1) η) = fun η => gl (a + 1) α (η j) := by
    funext η; rw [av_one h hP hπ₀, mul_one]
  have e2 : ibpR P π₀ H j (Hp Tt sv (a + 1) α) (fun _ => 1) (fun _ => 0) = fun η => 1 * R1 P π₀ H (a + 1)
      (Hp Tt sv (a + 1) α) η := by
    funext η; simp only [ibpR, R1, av_one h hP hπ₀, zero_add, one_mul]; rfl
  rw [e1, e2, dcond_R1 h hP hπ₀ hB hsm hsB har (EGf.const 1) (fun _ _ _ => rfl)] at key
  rw [key]
  congr 1
  rw [← condB_Hp h hP hπ₀ hB hsm hsB a (a + 1) α ω, condB_eq]
  exact dcond_congr hK hP hL (fun η => one_mul _) a ω

/-- `Ẽ[g_α ⟨s_β⟩ | 𝒢_a] = Σ_γ T_{αγ} (Ẽ[s_β s_γ | 𝒢_a] − δ Σ_{i>a} Ẽ[M_{i,β} M_{i,γ} | 𝒢_a])`. -/
theorem ibp_cross {a : ℕ} (har : a < r) (α β : ι) (ω : Branch M r) :
    dcond P (lfE π₀ H) a (fun η => gl (a + 1) α (η ⟨a + 1, by omega⟩) * av π₀ H (sv β) η) ω =
      ∑ γ, Tt (a + 1) α γ * (Qv P π₀ H sv a β γ ω - dl r * ∑ i ∈ Ioc a r, MMv P π₀ H sv a i β γ ω) := by
  set j : Fin (r + 1) := ⟨a + 1, by omega⟩
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have hj1 : 1 ≤ (j : ℕ) := by simp [j]
  set H' := Hp Tt sv (a + 1) α
  have hD := Hp_OB h hP hπ₀ hB hsm hsB (Tt := Tt) (a + 1) α
  have hs := sv_OB h hP hπ₀ hB hsm hsB β
  have key := ibp_dcond h hP hπ₀ j (v (a + 1) α) (hHd j hj1 α) hs (OB.const 0) hD (hsd j hj1 α β) (hv j hj1 α)
    (a := a) (by simp [j]) ω
  rw [key]
  have hc : ∀ i ∈ Icc (a + 1) r, OB _ (dcond P (lfE π₀ H) i (av π₀ H H')) := fun i hi =>
    h.condB_OB hP hπ₀ (Finset.mem_Icc.1 hi).2 hD
  have hsH : OB _ fun x => sv β x * H' x := hs.mul hD
  have e : ibpR P π₀ H j H' (sv β) (fun _ => 0) = fun η => av π₀ H (fun x => sv β x * H' x) η +
      (-(dl r)) * ∑ i ∈ Icc (a + 1) r, dcond P (lfE π₀ H) i (av π₀ H H') η * av π₀ H (sv β) η := by
    funext η; simp only [ibpR, zero_add]
    rw [Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have hE2 : ∀ i ∈ Icc (a + 1) r, EGf fun η => dcond P (lfE π₀ H) i (av π₀ H H') η * av π₀ H (sv β) η :=
    fun i hi => (EGf.of_OB (hc i hi)).mul (EGf.of_OB (hs.av h hπ₀))
  rw [e, dcond_add hK hP hL (EGf.of_OB (hsH.av h hπ₀)) ((EGf.sum _ hE2).const_mul _), dcond_const_mul hK hP hL,
    dcond_sum hK hP hL _ hE2]
  -- the first term
  have t1 : dcond P (lfE π₀ H) a (av π₀ H fun x => sv β x * H' x) ω = ∑ γ, Tt (a + 1) α γ * Qv P π₀ H sv a β γ ω := by
    have e' : (fun x => sv β x * H' x) = fun x => ∑ γ, Tt (a + 1) α γ * (sv β x * sv γ x) := by
      funext x; simp only [H', Hp, Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ => by ring
    rw [← condB_eq, e', condB_sum h.hK hP hπ₀ h.int hL univ (Tt (a + 1) α) (g := fun γ x => sv β x * sv γ x)
      (fun γ _ => (svv_OB h hP hπ₀ hB hsm hsB β γ).nice h) a ω]
    rfl
  -- the other terms
  have t2 : ∀ i ∈ Icc (a + 1) r, dcond P (lfE π₀ H) a
      (fun η => dcond P (lfE π₀ H) i (av π₀ H H') η * av π₀ H (sv β) η) ω =
      ∑ γ, Tt (a + 1) α γ * MMv P π₀ H sv a i β γ ω := fun i hi => by
    have hi' := Finset.mem_Icc.1 hi
    have hav := hs.av h hπ₀
    rw [← dcond_tower hK hP hL (EGf.of_OB (hc i hi)) (dcond_upTo _ i) hav.1 hav.2 (by omega) hi'.2 ω]
    have e' : (fun η => dcond P (lfE π₀ H) i (av π₀ H H') η * dcond P (lfE π₀ H) i (av π₀ H (sv β)) η) =
        fun η => ∑ γ, Tt (a + 1) α γ * (Mv P π₀ H sv i β η * Mv P π₀ H sv i γ η) := by
      funext η
      rw [← condB_eq, condB_Hp h hP hπ₀ hB hsm hsB i (a + 1) α η, Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ _ => by simp only [Mv, condB_eq]; ring
    have hM := fun γ => Mv_OB h hP hπ₀ hB hsm hsB hi'.2 γ (P := P)
    rw [e', dcond_sum hK hP hL _ fun γ _ => (EGf.of_OB ((hM β).mul (hM γ))).const_mul _]
    exact Finset.sum_congr rfl fun γ _ => by rw [dcond_const_mul hK hP hL]; rfl
  rw [t1, Finset.sum_congr rfl t2, Icc_succ_eq_Ioc, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  simp only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 1; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- `Ẽ[g_α M_{a+1,β} | 𝒢_a]` is the same, by the tower property. -/
theorem ibp_cross' {a : ℕ} (har : a < r) (α β : ι) (ω : Branch M r) :
    dcond P (lfE π₀ H) a (fun η => gl (a + 1) α (η ⟨a + 1, by omega⟩) * Mv P π₀ H sv (a + 1) β η) ω =
      ∑ γ, Tt (a + 1) α γ * (Qv P π₀ H sv a β γ ω - dl r * ∑ i ∈ Ioc a r, MMv P π₀ H sv a i β γ ω) := by
  have hav := (sv_OB h hP hπ₀ hB hsm hsB β).av h hπ₀
  rw [← ibp_cross h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd har α β ω]
  exact dcond_tower h.hK hP (h.lfE_lip hπ₀) (EGf.coord (hglc _ _) (hglle _ _) _) (upTo_coord _ le_rfl) hav.1 hav.2
    (Nat.le_succ a) (show a + 1 ≤ r by omega) ω

/-- The second moments of the field coordinates given `𝒢_a`. -/
theorem ibp_two {a : ℕ} (har : a < r) (α γ : ι) (ω : Branch M r) :
    dcond P (lfE π₀ H) a (fun η => gl (a + 1) α (η ⟨a + 1, by omega⟩) * gl (a + 1) γ (η ⟨a + 1, by omega⟩)) ω =
      (if γ = α then 1 else 0) + zt r (a + 1) * ∑ ε, Tt (a + 1) α ε *
        dcond P (lfE π₀ H) a (fun η => gl (a + 1) γ (η ⟨a + 1, by omega⟩) * av π₀ H (sv ε) η) ω := by
  set j : Fin (r + 1) := ⟨a + 1, by omega⟩
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have hj1 : 1 ≤ (j : ℕ) := by simp [j]
  have key := ibp_second h hP hπ₀ j (v (a + 1) α) (hHd j hj1 α) (Hp_OB h hP hπ₀ hB hsm hsB (a + 1) α) (hv j hj1 α)
    (hglc (a + 1) γ) (hglle (a + 1) γ) (hglv (a + 1) γ α) (a := a) (by simp [j]) ω
  rw [key]
  congr 1
  have hψ := EGf.coord (r := r) (hglc (a + 1) γ) (hglle (a + 1) γ) j
  rw [show ((j : ℕ)) = a + 1 from rfl, dcond_R1 h hP hπ₀ hB hsm hsB har hψ (upTo_coord j le_rfl) α ω]
  congr 1
  have hs := fun ε => (sv_OB h hP hπ₀ hB hsm hsB ε).av h hπ₀
  have e : (fun η => gl (a + 1) γ (η j) * av π₀ H (Hp Tt sv (a + 1) α) η) =
      fun η => ∑ ε, Tt (a + 1) α ε * (gl (a + 1) γ (η j) * av π₀ H (sv ε) η) := by
    funext η; rw [av_Hp h hP hπ₀ hB hsm hsB, Finset.mul_sum]; exact Finset.sum_congr rfl fun ε _ => by ring
  rw [e, dcond_sum hK hP hL _ fun ε _ => (hψ.mul (EGf.of_OB (hs ε))).const_mul _]
  exact Finset.sum_congr rfl fun ε _ => dcond_const_mul hK hP hL _ _ _ _

end CoreIbp

lemma disc_le {A B D : ℝ} (hq : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * D) (hD : 0 ≤ D) : B ^ 2 ≤ A * D := by
  rcases hD.lt_or_eq with hD | hD
  · have := hq (B / D)
    have e : A - 2 * (B / D) * B + (B / D) ^ 2 * D = A - B ^ 2 / D := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hD] at this
    linarith
  · have hB : B = 0 := by
      by_contra hB
      have := hq ((A + 1) / (2 * B))
      rw [← hD] at this
      have e : A - 2 * ((A + 1) / (2 * B)) * B + ((A + 1) / (2 * B)) ^ 2 * 0 = -1 := by field_simp; ring
      linarith
    rw [hB, ← hD]; simp

section CSsum

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] {r : ℕ} {P : ℕ → Measure M} {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {L : Branch M r → ℝ}
  (hL : LipB K L)
include hK hP hL

/-- Cauchy–Schwarz given `𝒢_a`, for vectors. -/
lemma dcond_cs_sum {κ : Type*} [Fintype κ] {f g : κ → Branch M r → ℝ} (hf : ∀ i, EGf (f i)) (hg : ∀ i, EGf (g i))
    (a : ℕ) (ω : Branch M r) :
    dcond P L a (fun η => ∑ i, f i η * g i η) ω ^ 2 ≤
      dcond P L a (fun η => ∑ i, f i η ^ 2) ω * dcond P L a (fun η => ∑ i, g i η ^ 2) ω := by
  have hff : EGf fun η => ∑ i, f i η ^ 2 := EGf.sum _ fun i _ => ((hf i).mul (hf i)).congr fun η => by ring
  have hgg : EGf fun η => ∑ i, g i η ^ 2 := EGf.sum _ fun i _ => ((hg i).mul (hg i)).congr fun η => by ring
  have hfg : EGf fun η => ∑ i, f i η * g i η := EGf.sum _ fun i _ => (hf i).mul (hg i)
  refine disc_le (fun t => ?_) (dcond_nonneg' hK hP hL (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) a ω)
  have h0 := dcond_nonneg' hK hP hL (φ := fun η => ∑ i, (f i η - t * g i η) ^ 2)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) a ω
  have e : (fun η => ∑ i, (f i η - t * g i η) ^ 2) = fun η => ((∑ i, f i η ^ 2) + (-2 * t) * ∑ i, f i η * g i η) +
      t ^ 2 * ∑ i, g i η ^ 2 := by
    funext η; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, dcond_add hK hP hL (hff.add (hfg.const_mul _)) (hgg.const_mul _), dcond_add hK hP hL hff (hfg.const_mul _),
    dcond_const_mul hK hP hL, dcond_const_mul hK hP hL] at h0
  linarith

end CSsum

lemma isUnit_of_low {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hT : ∀ w : ι → ℝ, c₀ * ∑ γ, w γ ^ 2 ≤ ∑ κ, (∑ γ, w γ * T γ κ) ^ 2) : IsUnit T := by
  refine Matrix.vecMul_injective_iff_isUnit.1 fun w w' hw => ?_
  have h0 : ∀ κ, ∑ γ, (w - w') γ * T γ κ = 0 := fun κ => by
    have := congrFun hw κ
    simp only [Matrix.vecMul, dotProduct] at this
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, this, sub_self]
  have h1 := hT (w - w')
  simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at h1
  have hs := Finset.sum_nonneg (fun γ (_ : γ ∈ univ) => sq_nonneg ((w - w') γ))
  have h2 : ∑ γ, (w - w') γ ^ 2 = 0 := le_antisymm (by nlinarith) hs
  funext γ
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 γ (Finset.mem_univ _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  simpa [sub_eq_zero] using this

section Step3

variable {M S ι : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] [Fintype ι] [DecidableEq ι] {r : ℕ} {P : ℕ → Measure M}
  {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {sv : ι → Branch M r × S → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hsm : ∀ α, Measurable (sv α)) (hsB : ∀ x, ∑ α, sv α x ^ 2 ≤ B)
  {v : ℕ → ι → M} {gl : ℕ → ι → M → ℝ} {Tt : ℕ → ι → ι → ℝ}
  (hv : ∀ (j : Fin (r + 1)), 1 ≤ (j : ℕ) → ∀ α, IbpDir (P j) (gl j α) (v j α))
  (hglc : ∀ j γ, Continuous (gl j γ)) (hglle : ∀ j γ z, |gl j γ z| ≤ ‖z‖)
  (hglv : ∀ j γ α z (s : ℝ), gl j γ (z + s • v j α) = gl j γ z + s * (if γ = α then 1 else 0))
  (hHd : ∀ (j : Fin (r + 1)), 1 ≤ (j : ℕ) → ∀ α, DirD j (v j α) (fun x => H x.1 x.2) (Hp Tt sv j α))
  (hsd : ∀ (j : Fin (r + 1)), 1 ≤ (j : ℕ) → ∀ α γ, DirD j (v j α) (sv γ) fun _ => 0)
include h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd

lemma Qv_symm (l : ℕ) (α β : ι) (ω : Branch M r) : Qv P π₀ H sv l α β ω = Qv P π₀ H sv l β α ω := by
  simp only [Qv]; congr 1; funext x; ring

lemma MMv_symm (a i : ℕ) (α β : ι) (ω : Branch M r) : MMv P π₀ H sv a i α β ω = MMv P π₀ H sv a i β α ω := by
  simp only [MMv]; congr 1; funext x; ring

lemma Hm_symm (a : ℕ) (ω : Branch M r) (α β : ι) : Hm P π₀ H sv a ω α β = Hm P π₀ H sv a ω β α := by
  simp only [Hm, Matrix.of_apply, Qv_symm h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd a α β,
    MMv_symm h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd a _ α β, mul_comm (Mv P π₀ H sv a α ω)]

set_option maxHeartbeats 2000000 in
/-- **Step 3** (`eq:trace_k`), given `𝒢_a`: `tr H_a² ≤ (c₀⁻¹ + B) Ẽ[‖M_{a+1} − M_a‖² | 𝒢_a]`, where
`T̃_{a+1}ᵀT̃_{a+1} ⪰ c₀`. -/
theorem step3 {a : ℕ} (har : a < r) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hTlow : ∀ w : ι → ℝ, c₀ * ∑ γ, w γ ^ 2 ≤ ∑ κ, (∑ γ, w γ * Tt (a + 1) γ κ) ^ 2)
    (hTs : ∀ α β, Tt (a + 1) α β = Tt (a + 1) β α) (ω : Branch M r) :
    ∑ α, ∑ β, Hm P π₀ H sv a ω α β ^ 2 ≤ (c₀⁻¹ + B) *
      (dcond P (lfE π₀ H) a (fun η => ∑ β, Mv P π₀ H sv (a + 1) β η ^ 2) ω - ∑ β, Mv P π₀ H sv a β ω ^ 2) := by
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  set j : Fin (r + 1) := ⟨a + 1, by omega⟩
  set L := lfE π₀ H
  set T := Tt (a + 1)
  set Hh := Hm P π₀ H sv a ω
  set m : ι → ℝ := fun β => Mv P π₀ H sv a β ω
  set ζ := zt r (a + 1)
  set G : ι → Branch M r → ℝ := fun γ η => gl (a + 1) γ (η j)
  set e : ι → ℝ := fun γ => dcond P L a (G γ) ω
  set Mn : ι → Branch M r → ℝ := fun β => Mv P π₀ H sv (a + 1) β
  have hG : ∀ γ, EGf (G γ) := fun γ => EGf.coord (hglc _ _) (hglle _ _) j
  have hMn : ∀ β, OB √B (Mn β) := fun β => Mv_OB h hP hπ₀ hB hsm hsB (show a + 1 ≤ r by omega) β
  have hMnE : ∀ β, EGf (Mn β) := fun β => EGf.of_OB (hMn β)
  have he : ∀ γ, e γ = ζ * ∑ κ, T γ κ * m κ := fun γ =>
    ibp_mean h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd har γ ω
  have hdM : ∀ β, dcond P L a (Mn β) ω = m β := fun β => by
    have hav := (sv_OB h hP hπ₀ hB hsm hsB β).av h hπ₀
    exact dcond_dcond hK hP hL hav.1 hav.2 (Nat.le_succ a) (show a + 1 ≤ r by omega) ω
  have hHh : ∀ κ β, Hh κ β = Qv P π₀ H sv a κ β ω - dl r * ∑ i ∈ Ioc a r, MMv P π₀ H sv a i κ β ω - ζ * (m κ * m β) :=
    fun κ β => rfl
  have hsyG : ∀ κ ε, Hh κ ε = (Qv P π₀ H sv a ε κ ω - dl r * ∑ i ∈ Ioc a r, MMv P π₀ H sv a i ε κ ω) -
      ζ * (m κ * m ε) := fun κ ε => by
    have e2 : ∑ i ∈ Ioc a r, MMv P π₀ H sv a i κ ε ω = ∑ i ∈ Ioc a r, MMv P π₀ H sv a i ε κ ω :=
      Finset.sum_congr rfl fun i _ => MMv_symm h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd a i κ ε ω
    rw [hHh, Qv_symm h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd a κ ε, e2]
  have rowH : ∀ γ ε, ∑ κ, T γ κ * Hh κ ε = ∑ κ, T γ κ * (Qv P π₀ H sv a ε κ ω -
      dl r * ∑ i ∈ Ioc a r, MMv P π₀ H sv a i ε κ ω) - e γ * m ε := fun γ ε => by
    have e3 : ∑ κ, T γ κ * (ζ * (m κ * m ε)) = e γ * m ε := by
      rw [he γ, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun κ _ => by ring
    rw [← e3, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun κ _ => by rw [hsyG κ ε]; ring
  -- (F1) the covariance of the field with the next conditional mean
  have F1 : ∀ γ β, dcond P L a (fun η => (Mn β η - m β) * (G γ η - e γ)) ω = ∑ κ, T γ κ * Hh κ β := fun γ β => by
    have ex : (fun η => (Mn β η - m β) * (G γ η - e γ)) = fun η => ((G γ η * Mn β η + (-e γ) * Mn β η) +
        (-m β) * G γ η) + m β * e γ := by funext η; ring
    rw [ex, dcond_add hK hP hL (((hG γ).mul (hMnE β)).add ((hMnE β).const_mul _) |>.add ((hG γ).const_mul _))
      (EGf.const _), dcond_add hK hP hL (((hG γ).mul (hMnE β)).add ((hMnE β).const_mul _)) ((hG γ).const_mul _),
      dcond_add hK hP hL ((hG γ).mul (hMnE β)) ((hMnE β).const_mul _), dcond_const_mul hK hP hL,
      dcond_const_mul hK hP hL, dcond_one hK hP hL (show a ≤ r by omega), hdM]
    have hc := ibp_cross' h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd har γ β ω
    change dcond P L a (fun η => G γ η * Mn β η) ω = _ at hc
    rw [hc, show dcond P L a (G γ) ω = e γ from rfl, rowH γ β]; ring
  -- (F2) the covariance of the field
  have hGc : ∀ γ, EGf fun η => G γ η - e γ := fun γ => (hG γ).sub (EGf.const _)
  have F2 : ∀ γ γ', dcond P L a (fun η => (G γ η - e γ) * (G γ' η - e γ')) ω =
      (if γ' = γ then 1 else 0) + ζ * ∑ ε, T γ ε * ∑ κ, T γ' κ * Hh κ ε := fun γ γ' => by
    have ex : (fun η => (G γ η - e γ) * (G γ' η - e γ')) = fun η => ((G γ η * G γ' η + (-e γ') * G γ η) +
        (-e γ) * G γ' η) + e γ * e γ' := by funext η; ring
    rw [ex, dcond_add hK hP hL (((hG γ).mul (hG γ')).add ((hG γ).const_mul _) |>.add ((hG γ').const_mul _))
      (EGf.const _), dcond_add hK hP hL (((hG γ).mul (hG γ')).add ((hG γ).const_mul _)) ((hG γ').const_mul _),
      dcond_add hK hP hL ((hG γ).mul (hG γ')) ((hG γ).const_mul _), dcond_const_mul hK hP hL,
      dcond_const_mul hK hP hL, dcond_one hK hP hL (show a ≤ r by omega)]
    have h2 := ibp_two h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd har γ γ' ω
    change dcond P L a (fun η => G γ η * G γ' η) ω = _ at h2
    rw [h2, show dcond P L a (G γ) ω = e γ from rfl, show dcond P L a (G γ') ω = e γ' from rfl]
    have h3 : ∀ ε, dcond P (lfE π₀ H) a (fun η => gl (a + 1) γ' (η ⟨a + 1, by omega⟩) * av π₀ H (sv ε) η) ω =
        ∑ κ, T γ' κ * Hh κ ε + e γ' * m ε := fun ε => by
        rw [rowH γ' ε]
        have := ibp_cross h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd har γ' ε ω
        change dcond P L a (fun η => G γ' η * av π₀ H (sv ε) η) ω = _ at this
        rw [this]; ring
    simp only [h3, mul_add, Finset.sum_add_distrib]
    have e4 : ζ * ∑ ε, T γ ε * (e γ' * m ε) = e γ * e γ' := by
      rw [he γ]; simp only [Finset.mul_sum]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ε _ => by ring
    rw [e4]; ring
  -- invertibility of `T` and the test matrix `A = H T⁻¹`
  have hU : IsUnit (Matrix.of T) := isUnit_of_low hc₀ hTlow
  set A : ι → ι → ℝ := fun β γ => (Matrix.of Hh * (Matrix.of T)⁻¹) β γ
  have hAT : ∀ β κ, ∑ γ, A β γ * T γ κ = Hh β κ := fun β κ => by
    have : Matrix.of Hh * (Matrix.of T)⁻¹ * Matrix.of T = Matrix.of Hh := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU), Matrix.mul_one]
    have e := congrFun (congrFun this β) κ
    rw [Matrix.mul_apply] at e
    simpa [A] using e
  -- the three conditional moments
  set f : ι → Branch M r → ℝ := fun β η => Mn β η - m β
  set g : ι → Branch M r → ℝ := fun β η => ∑ γ, A β γ * (G γ η - e γ)
  have hf : ∀ β, EGf (f β) := fun β => (hMnE β).sub (EGf.const _)
  have hg : ∀ β, EGf (g β) := fun β => EGf.sum _ fun γ _ => (hGc γ).const_mul _
  have cs := dcond_cs_sum hK hP hL hf hg a ω
  set hh := ∑ α, ∑ β, Hh α β ^ 2
  have X1 : dcond P L a (fun η => ∑ β, f β η * g β η) ω = hh := by
    rw [dcond_sum hK hP hL _ fun β _ => (hf β).mul (hg β)]
    have : ∀ β, dcond P L a (fun η => f β η * g β η) ω = ∑ κ, Hh β κ * Hh κ β := fun β => by
      have ex : (fun η => f β η * g β η) = fun η => ∑ γ, A β γ * ((Mn β η - m β) * (G γ η - e γ)) := by
        funext η; simp only [f, g, Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ => by ring
      rw [ex, dcond_sum hK hP hL _ fun γ _ => ((hf β).mul (hGc γ)).const_mul _]
      simp only [dcond_const_mul hK hP hL]
      rw [Finset.sum_congr rfl fun γ _ => by
        rw [show dcond P L a (fun η => (Mn β η - m β) * (G γ η - e γ)) ω = _ from F1 γ β]]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun κ _ => by rw [← hAT β κ, Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ => by ring
    rw [Finset.sum_congr rfl fun β _ => this β]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun κ _ => by
      rw [show Hh κ β = Hh β κ from Hm_symm h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd a ω κ β]; ring
  set D := dcond P L a (fun η => ∑ β, f β η ^ 2) ω
  have X2 : D = dcond P L a (fun η => ∑ β, Mn β η ^ 2) ω - ∑ β, m β ^ 2 := by
    have ex : (fun η => ∑ β, f β η ^ 2) = fun η => (∑ β, Mn β η ^ 2 + ∑ β, (-2 * m β) * Mn β η) + ∑ β, m β ^ 2 := by
      funext η; simp only [f, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun β _ => by ring
    have hsq : EGf fun η => ∑ β, Mn β η ^ 2 := EGf.sum _ fun β _ => ((hMnE β).mul (hMnE β)).congr fun η => by ring
    have hlin : EGf fun η => ∑ β, (-2 * m β) * Mn β η := EGf.sum _ fun β _ => (hMnE β).const_mul _
    simp only [D]
    rw [ex, dcond_add hK hP hL (hsq.add hlin) (EGf.const _), dcond_add hK hP hL hsq hlin,
      dcond_sum hK hP hL _ fun β _ => (hMnE β).const_mul _, dcond_one hK hP hL (show a ≤ r by omega)]
    simp only [dcond_const_mul hK hP hL, hdM]
    have : ∑ β, -2 * m β * m β = -2 * ∑ β, m β ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring
    rw [this]; ring
  have hD0 : 0 ≤ D := dcond_nonneg' hK hP hL (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) a ω
  have X3 : dcond P L a (fun η => ∑ β, g β η ^ 2) ω = ∑ β, ∑ γ, A β γ ^ 2 +
      ζ * ∑ β, qf Hh (fun κ => Hh β κ) := by
    rw [dcond_sum hK hP hL _ fun β _ => ((hg β).mul (hg β)).congr fun η => by ring]
    have : ∀ β, dcond P L a (fun η => g β η ^ 2) ω = ∑ γ, A β γ ^ 2 + ζ * qf Hh (fun κ => Hh β κ) := fun β => by
      have ex : (fun η => g β η ^ 2) = fun η => ∑ γ, ∑ γ', (A β γ * A β γ') * ((G γ η - e γ) * (G γ' η - e γ')) := by
        funext η; simp only [g]; rw [pow_two, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => by ring
      rw [ex, dcond_sum hK hP hL _ fun γ _ => EGf.sum _ fun γ' _ => ((hGc γ).mul (hGc γ')).const_mul _]
      simp only [dcond_sum hK hP hL _ fun γ' _ => ((hGc _).mul (hGc γ')).const_mul _, dcond_const_mul hK hP hL, F2]
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      congr 1
      · exact Finset.sum_congr rfl fun γ _ => by ring
      · simp only [qf]
        -- `Σ_γ Σ_γ' A_βγ A_βγ' ζ Σ_ε T_γε Σ_κ T_γ'κ H_κε = ζ Σ_κ Σ_ε H_βκ H_κε H_βε`
        have : ∀ γ γ', A β γ * A β γ' * (ζ * ∑ ε, T γ ε * ∑ κ, T γ' κ * Hh κ ε) =
            ζ * ∑ ε, ∑ κ, (A β γ * T γ ε) * (A β γ' * T γ' κ) * Hh κ ε := fun γ γ' => by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun κ _ => by ring
        rw [Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => this γ γ']
        simp only [← Finset.mul_sum]
        congr 1
        set F : ι → ι → ι → ι → ℝ := fun γ γ' ε κ => A β γ * T γ ε * (A β γ' * T γ' κ) * Hh κ ε
        calc ∑ γ, ∑ γ', ∑ ε, ∑ κ, F γ γ' ε κ = ∑ γ, ∑ ε, ∑ γ', ∑ κ, F γ γ' ε κ :=
              Finset.sum_congr rfl fun γ _ => Finset.sum_comm
          _ = ∑ ε, ∑ γ, ∑ γ', ∑ κ, F γ γ' ε κ := Finset.sum_comm
          _ = ∑ ε, ∑ γ, ∑ κ, ∑ γ', F γ γ' ε κ :=
              Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun γ _ => Finset.sum_comm
          _ = ∑ ε, ∑ κ, ∑ γ, ∑ γ', F γ γ' ε κ := Finset.sum_congr rfl fun ε _ => Finset.sum_comm
          _ = ∑ ε, ∑ κ, Hh β ε * Hh β κ * Hh κ ε := by
              refine Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun κ _ => ?_
              rw [← hAT β ε, ← hAT β κ, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ κ, ∑ ε, Hh β κ * Hh κ ε * Hh β ε := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ε _ => by ring
    rw [Finset.sum_congr rfl fun β _ => this β, Finset.sum_add_distrib, Finset.mul_sum]
  -- bounds on the two terms
  have hA2 : ∑ β, ∑ γ, A β γ ^ 2 ≤ c₀⁻¹ * hh := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    have := hTlow (fun γ => A β γ)
    simp only [hAT] at this
    rw [le_inv_mul_iff₀ hc₀]
    exact this
  have hq : ∑ β, qf Hh (fun κ => Hh β κ) ≤ B * hh := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    have hb := Hm_bounds h hP hπ₀ hB hsm hsB (show a ≤ r by omega) (fun κ => Hh β κ) ω
    linarith [hb.2.1, hb.2.2.2]
  have hz1 : ζ ≤ 1 := by
    have := zt_succ_add r a har.le
    have : 0 ≤ dl r * ((r : ℝ) - a) := mul_nonneg (dl_pos r).le (by
      have : (a : ℝ) ≤ r := by exact_mod_cast har.le
      linarith)
    linarith
  have hz0 : 0 ≤ ζ := zt_nonneg r (a + 1)
  have hh0 : 0 ≤ hh := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY2 : dcond P L a (fun η => ∑ β, g β η ^ 2) ω ≤ (c₀⁻¹ + B) * hh := by
    rw [X3]
    have : ζ * ∑ β, qf Hh (fun κ => Hh β κ) ≤ B * hh := by
      rcases le_or_gt 0 (∑ β, qf Hh (fun κ => Hh β κ)) with h0 | h0
      · exact (mul_le_of_le_one_left h0 hz1).trans hq
      · exact (mul_nonpos_of_nonneg_of_nonpos hz0 h0.le).trans (mul_nonneg hB hh0)
    linarith
  rw [X1] at cs
  rw [← X2]
  rcases hh0.lt_or_eq with hpos | hzero
  · have := cs.trans (mul_le_mul_of_nonneg_left hY2 hD0)
    have h5 : hh * hh ≤ (D * (c₀⁻¹ + B)) * hh := by nlinarith
    have := le_of_mul_le_mul_right h5 hpos
    linarith
  · rw [← hzero]
    exact mul_nonneg (add_nonneg (inv_nonneg.2 hc₀.le) hB) hD0

end Step3

/-! ### Linear algebra: Frobenius bounds from the Loewner order -/

section LinAlg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma qf_e_sub (X : ι → ι → ℝ) (hs : ∀ α β, X α β = X β α) (α β : ι) (t : ℝ) :
    qf X (fun γ => (if γ = β then 1 else 0) - t * (if γ = α then 1 else 0)) =
      X β β - 2 * t * X α β + t ^ 2 * X α α := by
  simp only [qf, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_eq]
  rw [hs β α]; ring

lemma minor_le (X : ι → ι → ℝ) (hs : ∀ α β, X α β = X β α) (hp : ∀ w, 0 ≤ qf X w) (α β : ι) :
    X α β ^ 2 ≤ X β β * X α α := by
  refine disc_le (fun t => ?_) ?_
  · have := hp fun γ => (if γ = β then 1 else 0) - t * (if γ = α then 1 else 0)
    rwa [qf_e_sub X hs] at this
  · have := hp fun γ => if γ = α then 1 else 0
    simpa [qf] using this

lemma diag_nonneg (X : ι → ι → ℝ) (hp : ∀ w, 0 ≤ qf X w) (α : ι) : 0 ≤ X α α := by
  have := hp fun γ => if γ = α then 1 else 0
  simpa [qf] using this

/-- A positive semi-definite matrix with trace at most `B` has `‖X‖_F² ≤ B²`. -/
lemma frob_le_of_trace (X : ι → ι → ℝ) (hs : ∀ α β, X α β = X β α) (hp : ∀ w, 0 ≤ qf X w) {B : ℝ}
    (htr : ∑ α, X α α ≤ B) : ∑ α, ∑ β, X α β ^ 2 ≤ B ^ 2 := by
  have h0 : 0 ≤ ∑ α, X α α := Finset.sum_nonneg fun α _ => diag_nonneg X hp α
  calc ∑ α, ∑ β, X α β ^ 2 ≤ ∑ α, ∑ β, X β β * X α α :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => minor_le X hs hp α β
    _ = (∑ α, X α α) ^ 2 := by
        rw [pow_two, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    _ ≤ B ^ 2 := pow_le_pow_left₀ h0 htr 2

lemma psd_of_qf (W : ι → ι → ℝ) (hs : ∀ α β, W α β = W β α) (hp : ∀ w, 0 ≤ qf W w) :
    (Matrix.of W).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_) fun v => ?_
  · simpa using hs j i
  · have := hp v
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, Matrix.of_apply]
    simpa only [qf, mul_assoc] using this

/-- `⟨Z, W⟩_F ≥ 0` for positive semi-definite `Z, W`. -/
lemma frobQ_nonneg (Z W : ι → ι → ℝ) (hZ : ∀ w, 0 ≤ qf Z w) (hWs : ∀ α β, W α β = W β α)
    (hW : ∀ w, 0 ≤ qf W w) : 0 ≤ ∑ α, ∑ β, Z α β * W α β := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 (psd_of_qf W hWs hW)
  have e : ∀ α β, W α β = ∑ i, v i α * v i β := fun α β => by
    have := congrFun (congrFun hv α) β
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using this
  have : ∑ α, ∑ β, Z α β * W α β = ∑ i, qf Z (v i) := by
    simp only [e, Finset.mul_sum, qf]
    calc ∑ α, ∑ β, ∑ i, Z α β * (v i α * v i β) = ∑ α, ∑ i, ∑ β, Z α β * (v i α * v i β) :=
          Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ i, ∑ α, ∑ β, Z α β * (v i α * v i β) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
          ring
  rw [this]
  exact Finset.sum_nonneg fun i _ => hZ _

/-- `0 ⪯ X ⪯ Y` implies `‖X‖_F ≤ ‖Y‖_F`. -/
lemma frob_mono (X Y : ι → ι → ℝ) (hXs : ∀ α β, X α β = X β α) (hYs : ∀ α β, Y α β = Y β α)
    (hX : ∀ w, 0 ≤ qf X w) (hXY : ∀ w, qf X w ≤ qf Y w) : ∑ α, ∑ β, X α β ^ 2 ≤ ∑ α, ∑ β, Y α β ^ 2 := by
  have hD : ∀ w, 0 ≤ qf (fun α β => Y α β - X α β) w := fun w => by
    have := hXY w
    have e : qf (fun α β => Y α β - X α β) w = qf Y w - qf X w := by
      simp only [qf, mul_sub, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hY : ∀ w, 0 ≤ qf Y w := fun w => (hX w).trans (hXY w)
  have h1 := frobQ_nonneg (fun α β => Y α β - X α β) Y hD hYs hY
  have h2 := frobQ_nonneg (fun α β => Y α β - X α β) X hD hXs hX
  have e : ∑ α, ∑ β, Y α β ^ 2 - ∑ α, ∑ β, X α β ^ 2 =
      ∑ α, ∑ β, (Y α β - X α β) * Y α β + ∑ α, ∑ β, (Y α β - X α β) * X α β := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
  linarith

end LinAlg

/-! ### Step 4: the sum over levels -/

section Numeric

lemma tele_ind (m : ℕ) (hm : 1 ≤ m) : ∀ n : ℕ, ∑ l ∈ range n,
    (if m ≤ l + 1 then (1 / ((l : ℝ) + 1) - 1 / ((l : ℝ) + 2)) else 0) =
      if n < m then 0 else 1 / (m : ℝ) - 1 / ((n : ℝ) + 1)
  | 0 => by simp; omega
  | n + 1 => by
    rw [Finset.sum_range_succ, tele_ind m hm n]
    by_cases h1 : n + 1 < m
    · have h2 : n < m := by omega
      have h3 : ¬ m ≤ n + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : n < m
      · have hm' : m = n + 1 := by omega
        subst hm'
        simp [h2]
        push_cast; ring
      · have h3 : m ≤ n + 1 := by omega
        simp [h1, h2, h3]
        push_cast; ring

lemma tail_sq (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    ∑ l ∈ (range n).filter (fun l => m ≤ l + 1), 1 / ((l : ℝ) + 1) ^ 2 ≤ 2 / (m : ℝ) := by
  rw [Finset.sum_filter]
  have h1 : ∀ l ∈ range n, (if m ≤ l + 1 then 1 / ((l : ℝ) + 1) ^ 2 else 0) ≤
      2 * (if m ≤ l + 1 then (1 / ((l : ℝ) + 1) - 1 / ((l : ℝ) + 2)) else 0) := fun l _ => by
    split_ifs
    · have e : 2 * (1 / ((l : ℝ) + 1) - 1 / ((l : ℝ) + 2)) - 1 / ((l : ℝ) + 1) ^ 2 =
          (l : ℝ) / (((l : ℝ) + 1) ^ 2 * ((l : ℝ) + 2)) := by field_simp; ring
      have : 0 ≤ (l : ℝ) / (((l : ℝ) + 1) ^ 2 * ((l : ℝ) + 2)) := by positivity
      linarith
    · simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, tele_ind m hm n]
  split_ifs
  · have : (0 : ℝ) ≤ 2 / m := by positivity
    linarith
  · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have e : (2 : ℝ) / m = 2 * (1 / m) := by ring
    rw [e]; linarith

/-- **The sum over levels** (`thm:skew_vanish`, Step 4), normalised: if `c_l ≤ 1`, `ζ_{l+1} c_l ≤ √y_l` and
`δ Σ y_l ≤ s`, then `δ Σ c_l ≤ (1 + √2) s^{1/3}`. -/
theorem level_sum_bound {r : ℕ} {s : ℝ} (hs : 0 < s) (c y : ℕ → ℝ) (hc0 : ∀ l, 0 ≤ c l) (hc1 : ∀ l, c l ≤ 1)
    (hy : ∀ l, 0 ≤ y l) (hcy : ∀ l ≤ r, zt r (l + 1) * c l ≤ √(y l))
    (hsum : dl r * ∑ l ∈ range (r + 1), y l ≤ s) :
    dl r * ∑ l ∈ range (r + 1), c l ≤ (1 + √2) * s ^ (1 / 3 : ℝ) := by
  have hd := dl_pos r
  have hd1 : dl r * ((r : ℝ) + 1) = 1 := by simp only [dl]; field_simp
  have hx0 : 0 < s ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hs _
  have hsq2 : 0 ≤ √2 := Real.sqrt_nonneg _
  have htriv : dl r * ∑ l ∈ range (r + 1), c l ≤ 1 := by
    have : ∑ l ∈ range (r + 1), c l ≤ ∑ l ∈ range (r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => hc1 l
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    push_cast at this
    nlinarith
  rcases le_or_gt 1 s with h1 | h1
  · have : 1 ≤ s ^ (1 / 3 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    nlinarith
  set x := s ^ (1 / 3 : ℝ)
  have hx3 : x ^ 3 = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  set I := range (r + 1)
  rw [← Finset.sum_filter_add_sum_filter_not I (fun l => zt r (l + 1) ≤ x)]
  -- the levels with `ζ_{l+1} ≤ x`
  have hA : dl r * ∑ l ∈ I.filter (fun l => zt r (l + 1) ≤ x), c l ≤ x := by
    have hsub : I.filter (fun l => zt r (l + 1) ≤ x) ⊆ range ⌊x / dl r⌋₊ := fun l hl => by
      have hl' := (Finset.mem_filter.1 hl).2
      simp only [zt] at hl'
      have : ((l : ℝ) + 1) ≤ x / dl r := by rw [le_div_iff₀ hd]; push_cast at hl'; linarith
      have := Nat.le_floor (n := l + 1) (by push_cast; exact this)
      exact Finset.mem_range.2 (by omega)
    have h1 : ∑ l ∈ I.filter (fun l => zt r (l + 1) ≤ x), c l ≤ ((I.filter (fun l => zt r (l + 1) ≤ x)).card : ℝ) := by
      have := Finset.sum_le_sum fun l (_ : l ∈ I.filter (fun l => zt r (l + 1) ≤ x)) => hc1 l
      simpa using this
    have h2 : ((I.filter (fun l => zt r (l + 1) ≤ x)).card : ℝ) ≤ x / dl r := by
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hd.le
    rwa [mul_div_cancel₀ _ hd.ne'] at this
  -- the other levels, by Cauchy–Schwarz
  set J := I.filter (fun l => ¬ zt r (l + 1) ≤ x)
  have hJ : ∀ l ∈ J, x < zt r (l + 1) := fun l hl => lt_of_not_ge (Finset.mem_filter.1 hl).2
  have hz : ∀ l ∈ J, 0 < zt r (l + 1) := fun l hl => hx0.trans (hJ l hl)
  have hB1 : ∑ l ∈ J, c l ≤ ∑ l ∈ J, (zt r (l + 1))⁻¹ * √(y l) := Finset.sum_le_sum fun l hl => by
    rw [le_inv_mul_iff₀ (hz l hl)]
    exact hcy l (by have := Finset.mem_range.1 (Finset.mem_filter.1 hl).1; omega)
  have hB2 := Real.sum_mul_le_sqrt_mul_sqrt J (fun l => (zt r (l + 1))⁻¹) fun l => √(y l)
  simp only [Real.sq_sqrt (hy _)] at hB2
  have hy' : ∑ l ∈ J, y l ≤ s / dl r := by
    rw [le_div_iff₀ hd, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l _ _ => hy l) hd.le) hsum
  -- the tail
  set m := ⌊x / dl r⌋₊ + 1
  have hm1 : 1 ≤ m := by omega
  have hmx : x < m * dl r := by
    have := Nat.lt_floor_add_one (x / dl r)
    rw [div_lt_iff₀ hd] at this
    push_cast [m]; exact this
  have hT : ∑ l ∈ J, ((zt r (l + 1))⁻¹) ^ 2 ≤ 2 / (m * dl r ^ 2) := by
    have hsub : J ⊆ (range (r + 1)).filter (fun l => m ≤ l + 1) := fun l hl => by
      refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hl).1, ?_⟩
      have := hJ l hl
      simp only [zt] at this
      by_contra hlt
      have : ((l : ℝ) + 1) ≤ ⌊x / dl r⌋₊ := by exact_mod_cast (by omega : l + 1 ≤ ⌊x / dl r⌋₊)
      have h5 := Nat.floor_le (a := x / dl r) (by positivity)
      have h6 : ((l : ℝ) + 1) * dl r ≤ x := by
        have := mul_le_mul_of_nonneg_right (this.trans h5) hd.le
        rwa [div_mul_cancel₀ _ hd.ne'] at this
      push_cast at *
      linarith
    have e : ∀ l, ((zt r (l + 1))⁻¹) ^ 2 = (dl r ^ 2)⁻¹ * (1 / ((l : ℝ) + 1) ^ 2) := fun l => by
      simp only [zt]; push_cast; field_simp
    simp only [e, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => by positivity).trans
      (tail_sq m hm1 (r + 1))) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hC : dl r * ∑ l ∈ J, c l ≤ √2 * x := by
    have h1 : dl r * ∑ l ∈ J, c l ≤ dl r * (√(∑ l ∈ J, ((zt r (l + 1))⁻¹) ^ 2) * √(∑ l ∈ J, y l)) :=
      mul_le_mul_of_nonneg_left (hB1.trans hB2) hd.le
    have h2 : √(∑ l ∈ J, ((zt r (l + 1))⁻¹) ^ 2) * √(∑ l ∈ J, y l) ≤ √(2 / (m * dl r ^ 2)) * √(s / dl r) :=
      mul_le_mul (Real.sqrt_le_sqrt hT) (Real.sqrt_le_sqrt hy') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h3 : dl r * (√(2 / (m * dl r ^ 2)) * √(s / dl r)) = √(2 * s / (m * dl r)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have : ∀ Y : ℝ, 0 ≤ Y → dl r * √Y = √(dl r ^ 2 * Y) := fun Y hY => by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hd.le]
      rw [this _ (by positivity)]
      congr 1; field_simp
    have h4 : √(2 * s / (m * dl r)) ≤ √(2 * s / x) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hx0 hmx.le)
    have h5 : √(2 * s / x) = √2 * x := by
      rw [← hx3, show 2 * x ^ 3 / x = 2 * x ^ 2 by field_simp, Real.sqrt_mul (by norm_num), Real.sqrt_sq hx0.le]
    calc dl r * ∑ l ∈ J, c l ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hd.le
      _ = _ := h3
      _ ≤ _ := h4
      _ = _ := h5
  rw [mul_add]
  linarith

end Numeric

/-! ### The unconditional bounds -/

section Global

variable {M S ι : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] [Fintype ι] [DecidableEq ι] {r : ℕ} {P : ℕ → Measure M}
  {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {sv : ι → Branch M r × S → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hsm : ∀ α, Measurable (sv α)) (hsB : ∀ x, ∑ α, sv α x ^ 2 ≤ B)
include h hP hπ₀ hB hsm hsB

lemma tlt_dcond {φ : Branch M r → ℝ} {C : ℝ} (hφ : OB C φ) {a : ℕ} (ha : a ≤ r) :
    tlt P (lfE π₀ H) (dcond P (lfE π₀ H) a φ) = tlt P (lfE π₀ H) φ := by
  have := tilt_tower h.hK hP (h.lfE_lip hπ₀) (ψ := fun _ => 1) hφ.1 measurable_const hφ.2 (D := 1) (fun _ => by simp)
    ha (fun _ _ _ => rfl)
  simpa only [one_mul] using this

lemma tlt_sq_le {φ : Branch M r → ℝ} {C : ℝ} (hφ : OB C φ) :
    tlt P (lfE π₀ H) φ ^ 2 ≤ tlt P (lfE π₀ H) fun ω => φ ω ^ 2 := by
  set t := tlt P (lfE π₀ H) φ
  have hφ2 : OB (C * C) fun ω => φ ω ^ 2 := by have := hφ.mul hφ; simpa [pow_two] using this
  have h0 : 0 ≤ tlt P (lfE π₀ H) fun ω => (φ ω - t) ^ 2 := by
    have := h.tlt_mono hP hπ₀ (OB.const 0) ((hφ.add (OB.const (-t))).mul (hφ.add (OB.const (-t))))
      (φ := fun _ => 0) (ψ := fun ω => (φ ω + -t) * (φ ω + -t)) fun ω => mul_self_nonneg _
    rw [h.tlt_const hP hπ₀] at this
    convert this using 2; funext ω; ring
  have e : (fun ω => (φ ω - t) ^ 2) = fun ω => (φ ω ^ 2 + (-2 * t) * φ ω) + t ^ 2 := by funext ω; ring
  rw [e, h.tlt_add hP hπ₀ (hφ2.add (hφ.const_mul _)) (OB.const _), h.tlt_add hP hπ₀ hφ2 (hφ.const_mul _),
    tlt_const_mul, h.tlt_const hP hπ₀] at h0
  linarith

lemma Qv_OB {l : ℕ} (hl : l ≤ r) (α β : ι) : OB B (Qv P π₀ H sv l α β) :=
  h.condB_OB hP hπ₀ hl (svv_OB h hP hπ₀ hB hsm hsB α β)

lemma MMv_OB {a i : ℕ} (hi : i ≤ r) (ha : a ≤ r) (α β : ι) : OB B (MMv P π₀ H sv a i α β) := by
  have hM := (Mv_OB h hP hπ₀ hB hsm hsB hi α (P := P)).mul (Mv_OB h hP hπ₀ hB hsm hsB hi β (P := P))
  rw [Real.mul_self_sqrt hB] at hM
  exact ⟨dcond_measurable h.hK hP (h.lfE_lip hπ₀) hM.1 a, dcond_bdd h.hK hP (h.lfE_lip hπ₀) hM.1 hM.2 ha⟩

lemma Hm_OB {a : ℕ} (ha : a ≤ r) (α β : ι) : ∃ C, OB C fun ω => Hm P π₀ H sv a ω α β := by
  have h1 := Qv_OB h hP hπ₀ hB hsm hsB ha α β
  have h2 : OB _ fun ω => ∑ i ∈ Ioc a r, MMv P π₀ H sv a i α β ω :=
    OB.sum _ fun i hi => MMv_OB h hP hπ₀ hB hsm hsB (Finset.mem_Ioc.1 hi).2 ha α β
  have h3 := (Mv_OB h hP hπ₀ hB hsm hsB ha α (P := P)).mul (Mv_OB h hP hπ₀ hB hsm hsB ha β (P := P))
  have := (h1.add ((h2.const_mul (dl r)).const_mul (-1))).add (h3.const_mul (-(zt r (a + 1))))
  exact ⟨_, by convert this using 1; funext ω; simp only [Hm]; ring⟩

lemma Cm_OB {l : ℕ} (hl : l ≤ r) (α β : ι) : ∃ C, OB C fun ω => Cm P π₀ H sv l ω α β := by
  have h1 := Qv_OB h hP hπ₀ hB hsm hsB hl α β
  have h3 := (Mv_OB h hP hπ₀ hB hsm hsB hl α (P := P)).mul (Mv_OB h hP hπ₀ hB hsm hsB hl β (P := P))
  have := h1.add (h3.const_mul (-1))
  exact ⟨_, by convert this using 1; funext ω; simp only [Cm]; ring⟩

lemma frob_OB {X : Branch M r → ι → ι → ℝ} (hX : ∀ α β, ∃ C, OB C fun ω => X ω α β) :
    ∃ C, OB C fun ω => ∑ α, ∑ β, X ω α β ^ 2 := by
  choose C hC using hX
  exact ⟨_, OB.sum _ fun α _ => OB.sum _ fun β _ => by
    have := (hC α β).mul (hC α β); simpa [pow_two] using this⟩

lemma sqrt_OB {f : Branch M r → ℝ} {C : ℝ} (hf : OB C f) : OB √C fun ω => √(f ω) :=
  ⟨Real.continuous_sqrt.measurable.comp hf.1, fun ω => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hf.2 ω))⟩

lemma trace_Cm_le {l : ℕ} (hl : l ≤ r) (ω : Branch M r) : ∑ α, Cm P π₀ H sv l ω α α ≤ B := by
  have e : ∑ α, Qv P π₀ H sv l α α ω = condB P π₀ H l (fun x => ∑ α, 1 * (sv α x * sv α x)) ω := by
    rw [condB_sum h.hK hP hπ₀ h.int (h.lfE_lip hπ₀) univ (fun _ => 1) (g := fun α x => sv α x * sv α x)
      (fun α _ => (svv_OB h hP hπ₀ hB hsm hsB α α).nice h) l ω]
    simp [Qv]
  have h1 : ∑ α, Cm P π₀ H sv l ω α α ≤ ∑ α, Qv P π₀ H sv l α α ω :=
    Finset.sum_le_sum fun α _ => by simp only [Cm]; nlinarith [sq_nonneg (Mv P π₀ H sv l α ω)]
  refine h1.trans (e ▸ ?_)
  have hb : OB B fun x => ∑ α, 1 * (sv α x * sv α x) :=
    ⟨Finset.measurable_fun_sum _ fun α _ => measurable_const.mul ((hsm α).mul (hsm α)), fun x => by
      have : 0 ≤ ∑ α, 1 * (sv α x * sv α x) := Finset.sum_nonneg fun α _ => by nlinarith
      rw [abs_of_nonneg this]
      simpa [pow_two] using hsB x⟩
  exact (le_abs_self _).trans ((h.condB_OB hP hπ₀ hl hb).2 ω)

lemma Cm_symm (l : ℕ) (ω : Branch M r) (α β : ι) : Cm P π₀ H sv l ω α β = Cm P π₀ H sv l ω β α := by
  simp only [Cm, Qv]; congr 1
  · congr 1; funext x; ring
  · ring

/-- `‖C_l‖_F ≤ B`. -/
lemma frob_Cm_le {l : ℕ} (hl : l ≤ r) (ω : Branch M r) : √(∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2) ≤ B := by
  have := frob_le_of_trace (Cm P π₀ H sv l ω) (Cm_symm h hP hπ₀ hB hsm hsB l ω)
    (fun w => (Hm_bounds h hP hπ₀ hB hsm hsB hl w ω).2.2.1) (trace_Cm_le h hP hπ₀ hB hsm hsB hl ω)
  calc _ ≤ √(B ^ 2) := Real.sqrt_le_sqrt this
    _ = B := Real.sqrt_sq hB

end Global

section Global2

variable {M S ι : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] [Fintype ι] [DecidableEq ι] {r : ℕ} {P : ℕ → Measure M}
  {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {sv : ι → Branch M r × S → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hsm : ∀ α, Measurable (sv α)) (hsB : ∀ x, ∑ α, sv α x ^ 2 ≤ B)
include h hP hπ₀ hB hsm hsB

lemma Hm_symm' (a : ℕ) (ω : Branch M r) (α β : ι) : Hm P π₀ H sv a ω α β = Hm P π₀ H sv a ω β α := by
  have e1 : Qv P π₀ H sv a α β ω = Qv P π₀ H sv a β α ω := by simp only [Qv]; congr 1; funext x; ring
  have e2 : ∀ i, MMv P π₀ H sv a i α β ω = MMv P π₀ H sv a i β α ω := fun i => by
    simp only [MMv]; congr 1; funext x; ring
  simp only [Hm, e1, e2, mul_comm (Mv P π₀ H sv a α ω)]

lemma sum_Qv_le {l : ℕ} (hl : l ≤ r) (ω : Branch M r) : ∑ α, Qv P π₀ H sv l α α ω ≤ B := by
  have e : ∑ α, Qv P π₀ H sv l α α ω = condB P π₀ H l (fun x => ∑ α, 1 * (sv α x * sv α x)) ω := by
    rw [condB_sum h.hK hP hπ₀ h.int (h.lfE_lip hπ₀) univ (fun _ => 1) (g := fun α x => sv α x * sv α x)
      (fun α _ => (svv_OB h hP hπ₀ hB hsm hsB α α).nice h) l ω]
    simp [Qv]
  have hb : OB B fun x => ∑ α, 1 * (sv α x * sv α x) :=
    ⟨Finset.measurable_fun_sum _ fun α _ => measurable_const.mul ((hsm α).mul (hsm α)), fun x => by
      have : 0 ≤ ∑ α, 1 * (sv α x * sv α x) := Finset.sum_nonneg fun α _ => by nlinarith
      rw [abs_of_nonneg this]
      simpa [pow_two] using hsB x⟩
  rw [e]
  exact (le_abs_self _).trans ((h.condB_OB hP hπ₀ hl hb).2 ω)

lemma sum_Mv_sq_le {l : ℕ} (hl : l ≤ r) (ω : Branch M r) : ∑ β, Mv P π₀ H sv l β ω ^ 2 ≤ B := by
  refine le_trans (Finset.sum_le_sum fun β _ => ?_) (sum_Qv_le h hP hπ₀ hB hsm hsB hl ω)
  have := condB_sq_le h hP hπ₀ hB hsm hsB (sv_OB h hP hπ₀ hB hsm hsB β) hl ω
  simpa [Mv, Qv, pow_two] using this

/-- `ζ_{l+1} ‖C_l‖_F ≤ ‖H_l‖_F`. -/
lemma zt_frob_Cm_le {l : ℕ} (hl : l ≤ r) (ω : Branch M r) :
    zt r (l + 1) * √(∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2) ≤ √(∑ α, ∑ β, Hm P π₀ H sv l ω α β ^ 2) := by
  have hz := zt_nonneg r (l + 1)
  have hb := fun w => Hm_bounds h hP hπ₀ hB hsm hsB hl w ω (P := P)
  have hq : ∀ w, qf (fun α β => zt r (l + 1) * Cm P π₀ H sv l ω α β) w = zt r (l + 1) * qf (Cm P π₀ H sv l ω) w :=
    fun w => by
      simp only [qf, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have := frob_mono (fun α β => zt r (l + 1) * Cm P π₀ H sv l ω α β) (Hm P π₀ H sv l ω)
    (fun α β => by rw [Cm_symm h hP hπ₀ hB hsm hsB l ω α β]) (Hm_symm' h hP hπ₀ hB hsm hsB l ω)
    (fun w => by rw [hq]; exact mul_nonneg hz (hb w).2.2.1) (fun w => by rw [hq]; exact (hb w).1)
  have e : ∑ α, ∑ β, (zt r (l + 1) * Cm P π₀ H sv l ω α β) ^ 2 =
      zt r (l + 1) ^ 2 * ∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2 := by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [e] at this
  calc zt r (l + 1) * √(∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2)
      = √(zt r (l + 1) ^ 2 * ∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz]
    _ ≤ _ := Real.sqrt_le_sqrt this

lemma Hm_last (ω : Branch M r) : Hm P π₀ H sv r ω = Cm P π₀ H sv r ω := by
  funext α β
  have h1 : zt r (r + 1) = 1 := by simp only [zt, dl]; push_cast; field_simp
  simp [Hm, Cm, h1]

end Global2

section Final

variable {M S ι : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] [Fintype ι] [DecidableEq ι] {r : ℕ} {P : ℕ → Measure M}
  {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {sv : ι → Branch M r × S → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hsm : ∀ α, Measurable (sv α)) (hsB : ∀ x, ∑ α, sv α x ^ 2 ≤ B)
  {v : ℕ → ι → M} {gl : ℕ → ι → M → ℝ} {Tt : ℕ → ι → ι → ℝ}
  (hv : ∀ (j : Fin (r + 1)), 1 ≤ (j : ℕ) → ∀ α, IbpDir (P j) (gl j α) (v j α))
  (hglc : ∀ j γ, Continuous (gl j γ)) (hglle : ∀ j γ z, |gl j γ z| ≤ ‖z‖)
  (hglv : ∀ j γ α z (s : ℝ), gl j γ (z + s • v j α) = gl j γ z + s * (if γ = α then 1 else 0))
  (hHd : ∀ (j : Fin (r + 1)), 1 ≤ (j : ℕ) → ∀ α, DirD j (v j α) (fun x => H x.1 x.2) (Hp Tt sv j α))
  (hsd : ∀ (j : Fin (r + 1)), 1 ≤ (j : ℕ) → ∀ α γ, DirD j (v j α) (sv γ) fun _ => 0)
  {c₀ : ℝ} (hc₀ : 0 < c₀)
  (hTlow : ∀ j, 1 ≤ j → j ≤ r → ∀ w : ι → ℝ, c₀ * ∑ γ, w γ ^ 2 ≤ ∑ κ, (∑ γ, w γ * Tt j γ κ) ^ 2)
  (hTs : ∀ j α β, Tt j α β = Tt j β α)
include h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd hc₀ hTlow hTs

/-- **Steps 2–3**: `Σ_l Ẽ‖H_l‖_F² ≤ (c₀⁻¹ + B) B + B²`. -/
theorem sum_Hm_sq :
    ∑ l ∈ range (r + 1), tlt P (lfE π₀ H) (fun ω => ∑ α, ∑ β, Hm P π₀ H sv l ω α β ^ 2) ≤
      (c₀⁻¹ + B) * B + B ^ 2 := by
  set L := lfE π₀ H
  set y : ℕ → ℝ := fun l => tlt P L fun ω => ∑ α, ∑ β, Hm P π₀ H sv l ω α β ^ 2
  set T : ℕ → ℝ := fun l => tlt P L fun ω => ∑ β, Mv P π₀ H sv l β ω ^ 2
  set c := c₀⁻¹ + B
  have hHOB : ∀ l ≤ r, ∃ C, OB C fun ω => ∑ α, ∑ β, Hm P π₀ H sv l ω α β ^ 2 := fun l hl =>
    frob_OB h hP hπ₀ hB hsm hsB fun α β => Hm_OB h hP hπ₀ hB hsm hsB hl α β
  have hMOB : ∀ l ≤ r, OB _ fun ω => ∑ β, Mv P π₀ H sv l β ω ^ 2 := fun l hl =>
    OB.sum _ fun β _ => by
      have := (Mv_OB h hP hπ₀ hB hsm hsB hl β (P := P)).mul (Mv_OB h hP hπ₀ hB hsm hsB hl β (P := P))
      simpa [pow_two] using this
  have hy0 : ∀ l, 0 ≤ y l := fun l => by
    rcases le_or_gt l r with hl | hl
    · obtain ⟨C, hC⟩ := hHOB l hl
      have := h.tlt_mono hP hπ₀ (OB.const 0) hC (φ := fun _ => 0)
        fun ω => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rwa [h.tlt_const hP hπ₀] at this
    · simp only [y, tlt]
      exact integral_nonneg fun ω => mul_nonneg (by rw [prod_Wt]; exact (exp_pos _).le)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- each level `a < r`
  have hstep : ∀ a < r, y a ≤ c * (T (a + 1) - T a) := fun a har => by
    obtain ⟨C, hC⟩ := hHOB a har.le
    have hM1 := hMOB (a + 1) har
    have hM0 := hMOB a har.le
    have hd := (OB.mk (dcond_measurable h.hK hP (h.lfE_lip hπ₀) hM1.1 a)
      (dcond_bdd h.hK hP (h.lfE_lip hπ₀) hM1.1 hM1.2 har.le))
    have := h.tlt_mono hP hπ₀ hC ((hd.add (hM0.const_mul (-1))).const_mul c) fun ω =>
      (step3 h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd har hc₀ (hTlow (a + 1) (by omega) har)
        (hTs (a + 1)) ω).trans (le_of_eq (by ring))
    rw [tlt_const_mul, h.tlt_add hP hπ₀ hd (hM0.const_mul _), tlt_const_mul,
      tlt_dcond h hP hπ₀ hB hsm hsB hM1 har.le] at this
    simp only [y, T]; linarith
  have hyr : y r ≤ B ^ 2 := by
    obtain ⟨C, hC⟩ := hHOB r le_rfl
    have := h.tlt_mono hP hπ₀ hC (OB.const (B ^ 2)) (ψ := fun _ => B ^ 2) fun ω => by
      rw [Hm_last h hP hπ₀ hB hsm hsB ω]
      exact frob_le_of_trace _ (Cm_symm h hP hπ₀ hB hsm hsB r ω)
        (fun w => (Hm_bounds h hP hπ₀ hB hsm hsB le_rfl w ω).2.2.1) (trace_Cm_le h hP hπ₀ hB hsm hsB le_rfl ω)
    rwa [h.tlt_const hP hπ₀] at this
  have hTr : T r ≤ B := by
    have := h.tlt_mono hP hπ₀ (hMOB r le_rfl) (OB.const B) (ψ := fun _ => B) fun ω =>
      sum_Mv_sq_le h hP hπ₀ hB hsm hsB le_rfl ω
    rwa [h.tlt_const hP hπ₀] at this
  have hT0 : 0 ≤ T 0 := by
    have := h.tlt_mono hP hπ₀ (OB.const 0) (hMOB 0 (Nat.zero_le r)) (φ := fun _ => 0) fun ω =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rwa [h.tlt_const hP hπ₀] at this
  have hc : 0 ≤ c := add_nonneg (inv_nonneg.2 hc₀.le) hB
  have hsumy : ∑ l ∈ range (r + 1), y l ≤ c * B + B ^ 2 := by
    rw [Finset.sum_range_succ]
    have h1 : ∑ a ∈ range r, y a ≤ ∑ a ∈ range r, c * (T (a + 1) - T a) :=
      Finset.sum_le_sum fun a ha => hstep a (Finset.mem_range.1 ha)
    rw [← Finset.mul_sum, Finset.sum_range_sub (f := T)] at h1
    nlinarith
  exact hsumy

/-- **Steps 2–4**: `δ Σ_l Ẽ‖C_l‖_F ≤ (1 + √2) B s^{1/3}`, `s = δ/(c₀B) + 2δ`. -/
theorem sum_frob_Cm (hBpos : 0 < B) :
    dl r * ∑ l ∈ range (r + 1), tlt P (lfE π₀ H) (fun ω => √(∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2)) ≤
      (1 + √2) * B * (dl r / (c₀ * B) + 2 * dl r) ^ (1 / 3 : ℝ) := by
  set L := lfE π₀ H
  set y : ℕ → ℝ := fun l => tlt P L fun ω => ∑ α, ∑ β, Hm P π₀ H sv l ω α β ^ 2
  set c := c₀⁻¹ + B
  have hHOB : ∀ l ≤ r, ∃ C, OB C fun ω => ∑ α, ∑ β, Hm P π₀ H sv l ω α β ^ 2 := fun l hl =>
    frob_OB h hP hπ₀ hB hsm hsB fun α β => Hm_OB h hP hπ₀ hB hsm hsB hl α β
  have hCOB : ∀ l ≤ r, ∃ C, OB C fun ω => ∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2 := fun l hl =>
    frob_OB h hP hπ₀ hB hsm hsB fun α β => Cm_OB h hP hπ₀ hB hsm hsB hl α β
  have hy0 : ∀ l, 0 ≤ y l := fun l => by
    simp only [y, tlt]
    exact integral_nonneg fun ω => mul_nonneg (by rw [prod_Wt]; exact (exp_pos _).le)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsumy : ∑ l ∈ range (r + 1), y l ≤ c * B + B ^ 2 :=
    sum_Hm_sq h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd hc₀ hTlow hTs
  -- normalise and apply the numerical lemma
  set nC : ℕ → ℝ := fun l => tlt P L fun ω => √(∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2)
  set s := dl r / (c₀ * B) + 2 * dl r
  have hs : 0 < s := by have := dl_pos r; positivity
  have hnC0 : ∀ l, 0 ≤ nC l := fun l => by
    simp only [nC, tlt]
    exact integral_nonneg fun ω => mul_nonneg (by rw [prod_Wt]; exact (exp_pos _).le) (Real.sqrt_nonneg _)
  have hnC1 : ∀ l ≤ r, nC l ≤ B := fun l hl => by
    obtain ⟨C, hC⟩ := hCOB l hl
    have := h.tlt_mono hP hπ₀ (sqrt_OB h hP hπ₀ hB hsm hsB hC) (OB.const B) (ψ := fun _ => B)
      fun ω => frob_Cm_le h hP hπ₀ hB hsm hsB hl ω
    rwa [h.tlt_const hP hπ₀] at this
  have hzc : ∀ l ≤ r, zt r (l + 1) * nC l ≤ √(y l) := fun l hl => by
    obtain ⟨C, hC⟩ := hCOB l hl
    obtain ⟨D, hD⟩ := hHOB l hl
    have hsC := sqrt_OB h hP hπ₀ hB hsm hsB hC
    have hsD := sqrt_OB h hP hπ₀ hB hsm hsB hD
    have h1 := h.tlt_mono hP hπ₀ (hsC.const_mul (zt r (l + 1))) hsD fun ω =>
      zt_frob_Cm_le h hP hπ₀ hB hsm hsB hl ω
    rw [tlt_const_mul] at h1
    have h2 := tlt_sq_le h hP hπ₀ hB hsm hsB hsD
    have e : (fun ω => √(∑ α, ∑ β, Hm P π₀ H sv l ω α β ^ 2) ^ 2) = fun ω => ∑ α, ∑ β, Hm P π₀ H sv l ω α β ^ 2 :=
      funext fun ω => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [e] at h2
    exact h1.trans (Real.le_sqrt_of_sq_le h2)
  have key := level_sum_bound (r := r) hs (fun l => if l ≤ r then nC l / B else 0) (fun l => y l / B ^ 2)
    (fun l => by split_ifs <;> [exact div_nonneg (hnC0 l) hB; exact le_rfl])
    (fun l => by
      split_ifs with hl
      · rw [div_le_one hBpos]; exact hnC1 l hl
      · norm_num)
    (fun l => div_nonneg (hy0 l) (sq_nonneg _))
    (fun l hl => by
      rw [if_pos hl, Real.sqrt_div' _ (sq_nonneg B), Real.sqrt_sq hB, mul_div_assoc']
      exact div_le_div_of_nonneg_right (hzc l hl) hB)
    (by
      rw [← Finset.sum_div, mul_div_assoc', div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hsumy (dl_pos r).le
      have e : s * B ^ 2 = dl r * (c * B + B ^ 2) := by
        simp only [s, c]; field_simp; ring
      linarith)
  have e2 : ∑ l ∈ range (r + 1), (if l ≤ r then nC l / B else 0) = (∑ l ∈ range (r + 1), nC l) / B := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun l hl => by rw [if_pos (by have := Finset.mem_range.1 hl; omega)]
  rw [e2, mul_div_assoc', div_le_iff₀ hBpos] at key
  linarith

end Final

/-! ### Step 1: from the thermal Gram overlap to the covariance -/

section StepOne

variable {N k : ℕ}

lemma sum4_comm (F : Fin k → Fin k → Fin N → Fin N → ℝ) :
    ∑ a, ∑ b, ∑ i, ∑ j, F a b i j = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := by
  calc ∑ a, ∑ b, ∑ i, ∑ j, F a b i j = ∑ a, ∑ i, ∑ b, ∑ j, F a b i j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, F a b i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, F a b i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The algebra of Step 1: with `C = Q − mmᵀ ⪰ 0` and `tr Q ≤ B`,
`Σ_{ab} [Σ_{ij} Q_{ia,ja} Q_{ib,jb} − (Σ_i m_{ia} m_{ib})²] ≤ 2√k B ‖C‖_F`. -/
lemma stepone_alg (Q : Fin N × Fin k → Fin N × Fin k → ℝ) (m : Fin N × Fin k → ℝ)
    (hs : ∀ α β, Q α β - m α * m β = Q β α - m β * m α)
    (hp : ∀ w, 0 ≤ qf (fun α β => Q α β - m α * m β) w) {B : ℝ} (htr : ∑ α, Q α α ≤ B) :
    ∑ a, ∑ b, ((∑ i, ∑ j, Q (i, a) (j, a) * Q (i, b) (j, b)) - (∑ i, m (i, a) * m (i, b)) ^ 2) ≤
      2 * √k * B * √(∑ α, ∑ β, (Q α β - m α * m β) ^ 2) := by
  set C : Fin N × Fin k → Fin N × Fin k → ℝ := fun α β => Q α β - m α * m β
  set c : Fin N → Fin N → ℝ := fun i j => ∑ a, C (i, a) (j, a)
  set μ : Fin N → Fin N → ℝ := fun i j => ∑ a, m (i, a) * m (j, a)
  set FC := ∑ α, ∑ β, C α β ^ 2
  set d : Fin N → ℝ := fun i => ∑ a, C (i, a) (i, a)
  set nm : Fin N → ℝ := fun i => ∑ a, m (i, a) ^ 2
  have hCd : ∀ α, 0 ≤ C α α := diag_nonneg C hp
  -- the left side
  have hL : ∑ a, ∑ b, ((∑ i, ∑ j, Q (i, a) (j, a) * Q (i, b) (j, b)) - (∑ i, m (i, a) * m (i, b)) ^ 2) =
      ∑ i, ∑ j, (c i j ^ 2 + 2 * (c i j * μ i j)) := by
    have e1 : ∀ i j, c i j ^ 2 + 2 * (c i j * μ i j) =
        (∑ a, Q (i, a) (j, a)) * (∑ b, Q (i, b) (j, b)) - μ i j * μ i j := fun i j => by
      have : ∑ a, Q (i, a) (j, a) = c i j + μ i j := by
        simp only [c, μ, C, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [this]; ring
    simp only [e1, Finset.sum_mul_sum, μ]
    simp only [← Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
    rw [← sum4_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hL]
  -- `Σ c² ≤ k ‖C‖_F²`
  have hc1 : ∑ i, ∑ j, c i j ^ 2 ≤ k * FC := by
    have h1 : ∀ i j, c i j ^ 2 ≤ k * ∑ a, C (i, a) (j, a) ^ 2 := fun i j => by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k))) (f := fun a => C (i, a) (j, a))
      simpa using this
    have h2 : ∑ i, ∑ j, ∑ a, C (i, a) (j, a) ^ 2 ≤ FC := by
      simp only [FC, Fintype.sum_prod_type]
      calc ∑ i, ∑ j, ∑ a, C (i, a) (j, a) ^ 2 = ∑ i, ∑ a, ∑ j, C (i, a) (j, a) ^ 2 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ =>
            Finset.single_le_sum (f := fun b => C (i, a) (j, b) ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)
    calc ∑ i, ∑ j, c i j ^ 2 ≤ ∑ i, ∑ j, k * ∑ a, C (i, a) (j, a) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
      _ = k * ∑ i, ∑ j, ∑ a, C (i, a) (j, a) ^ 2 := by simp only [Finset.mul_sum]
      _ ≤ k * FC := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  -- `Σ c² ≤ (tr C)²`
  have hc2 : ∑ i, ∑ j, c i j ^ 2 ≤ (∑ i, d i) ^ 2 := by
    have h1 : ∀ i j, c i j ^ 2 ≤ d i * d j := fun i j => by
      have h3 : |c i j| ≤ ∑ a, √(C (i, a) (i, a)) * √(C (j, a) (j, a)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [← Real.sqrt_mul (hCd _), ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        have := minor_le C hs hp (i, a) (j, a)
        linarith [mul_comm (C (j, a) (j, a)) (C (i, a) (i, a))]
      have h4 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun a => √(C (i, a) (i, a))) fun a => √(C (j, a) (j, a))
      simp only [Real.sq_sqrt (hCd _)] at h4
      calc c i j ^ 2 = |c i j| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ a, √(C (i, a) (i, a)) * √(C (j, a) (j, a))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        _ ≤ _ := h4
    calc ∑ i, ∑ j, c i j ^ 2 ≤ ∑ i, ∑ j, d i * d j := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
      _ = (∑ i, d i) ^ 2 := by rw [pow_two, Finset.sum_mul_sum]
  -- `Σ μ² ≤ ‖m‖⁴`
  have hμ : ∑ i, ∑ j, μ i j ^ 2 ≤ (∑ i, nm i) ^ 2 := by
    calc ∑ i, ∑ j, μ i j ^ 2 ≤ ∑ i, ∑ j, nm i * nm j := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_mul_sq_le_sq_mul_sq univ (fun a => m (i, a)) fun a => m (j, a)
      _ = (∑ i, nm i) ^ 2 := by rw [pow_two, Finset.sum_mul_sum]
  -- traces
  have htrC : ∑ i, d i = ∑ α, Q α α - ∑ i, nm i := by
    simp only [d, nm, C, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  have hd0 : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => hCd _
  have hnm0 : 0 ≤ ∑ i, nm i := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  -- Cauchy–Schwarz on the cross term
  set X := √(∑ i, ∑ j, c i j ^ 2)
  set Y := √(∑ i, ∑ j, μ i j ^ 2)
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hcross : ∑ i, ∑ j, c i j * μ i j ≤ X * Y := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin N × Fin N)) (fun p => c p.1 p.2) fun p => μ p.1 p.2
    simp only [Fintype.sum_prod_type] at h1
    calc ∑ i, ∑ j, c i j * μ i j ≤ |∑ i, ∑ j, c i j * μ i j| := le_abs_self _
      _ = √((∑ i, ∑ j, c i j * μ i j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √((∑ i, ∑ j, c i j ^ 2) * ∑ i, ∑ j, μ i j ^ 2) := Real.sqrt_le_sqrt h1
      _ = X * Y := Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have hXk : X ≤ √k * √FC := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]; exact Real.sqrt_le_sqrt hc1
  have hXt : X ≤ ∑ i, d i := by
    calc X ≤ √((∑ i, d i) ^ 2) := Real.sqrt_le_sqrt hc2
      _ = _ := Real.sqrt_sq hd0
  have hYt : Y ≤ ∑ i, nm i := by
    calc Y ≤ √((∑ i, nm i) ^ 2) := Real.sqrt_le_sqrt hμ
      _ = _ := Real.sqrt_sq hnm0
  have hXX : ∑ i, ∑ j, c i j ^ 2 = X * X := (Real.mul_self_sqrt
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hsum : ∑ i, ∑ j, (c i j ^ 2 + 2 * (c i j * μ i j)) =
      ∑ i, ∑ j, c i j ^ 2 + 2 * ∑ i, ∑ j, c i j * μ i j := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum, hXX]
  have h2 : X + 2 * Y ≤ 2 * B := by linarith
  have hB : 0 ≤ X + 2 * Y := by have := Real.sqrt_nonneg (∑ i, ∑ j, μ i j ^ 2); linarith
  calc X * X + 2 * ∑ i, ∑ j, c i j * μ i j ≤ X * (X + 2 * Y) := by nlinarith
    _ ≤ (√k * √FC) * (2 * B) := mul_le_mul hXk h2 hB (by positivity)
    _ = _ := by ring

end StepOne

/-! ### Step 1 for the cascade -/

/-- The Gram overlap `Γ¹² = S(x)ᵀS(y)/N`, entry by entry, for `S_{ia} = s_{(i,a)}`. -/
def GmS {X : Type*} {N k : ℕ} (sv : Fin N × Fin k → X → ℝ) (x y : X) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => (N : ℝ)⁻¹ * ∑ i, sv (i, a) x * sv (i, b) y

section PairCalc

variable {M S ι : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] {r : ℕ} {P : ℕ → Measure M}
  {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0)
include h hP hπ₀

omit [NormedSpace ℝ M] [IsFiniteMeasure π₀] h hP hπ₀ in
lemma condPair_upTo_arg {l : ℕ} {G : Branch M r → Branch M r × S → Branch M r × S → ℝ}
    (hG : ∀ ω₁ ω₂ : Branch M r, (∀ i : Fin (r + 1), (i : ℕ) ≤ l → ω₁ i = ω₂ i) → G ω₁ = G ω₂) (ω : Branch M r) :
    condPair P π₀ H l (fun x y => G x.1 x y) ω = condPair P π₀ H l (G ω) ω := by
  simp only [condPair, condB]
  refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
  have e : G (spl ω ω' l) = G ω := hG _ _ fun i hi => spl_le ω ω' hi
  simp only [e]

lemma HOK.condPair_sum {l : ℕ} (hl : l ≤ r) {T : Type*} (I : Finset T) {F : T → Branch M r × S → Branch M r × S → ℝ}
    {C : T → ℝ} (hF : ∀ t ∈ I, PB (C t) (F t)) (ω : Branch M r) :
    condPair P π₀ H l (fun x y => ∑ t ∈ I, F t x y) ω = ∑ t ∈ I, condPair P π₀ H l (F t) ω := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using h.condPair_const hP hπ₀ hl 0 ω
  | insert a I ha ih =>
    have h1 := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [h.condPair_add hP hπ₀ hl (hF a (Finset.mem_insert_self _ _)) (PB.sum I h1), ih h1]

/-- Two independent replicas given `𝒢_l`: `Ẽ[Σ_t w_t g_t(x¹) g'_t(x²) | 𝒢_l] = Σ_t w_t Ẽ[g_t|𝒢_l] Ẽ[g'_t|𝒢_l]`. -/
lemma condPair_sum_prod {l : ℕ} {T : Type*} (I : Finset T) (w : T → ℝ) {C : ℝ} {g g' : T → Branch M r × S → ℝ}
    (hg : ∀ t ∈ I, OB C (g t)) (hg' : ∀ t ∈ I, OB C (g' t)) (ω : Branch M r) :
    condPair P π₀ H l (fun x y => ∑ t ∈ I, w t * (g t x * g' t y)) ω =
      ∑ t ∈ I, w t * (condB P π₀ H l (g t) ω * condB P π₀ H l (g' t) ω) := by
  have h1 : ∀ x, condB P π₀ H l (fun y => ∑ t ∈ I, w t * (g t x * g' t y)) ω =
      ∑ t ∈ I, (w t * condB P π₀ H l (g' t) ω) * g t x := fun x => by
    have := condB_sum h.hK hP hπ₀ h.int (h.lfE_lip hπ₀) I (fun t => w t * g t x) (g := g')
      (fun t ht => (hg' t ht).nice h) l ω
    rw [show (fun y => ∑ t ∈ I, w t * (g t x * g' t y)) = fun y => ∑ t ∈ I, w t * g t x * g' t y from
      funext fun y => Finset.sum_congr rfl fun t _ => by ring, this]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [condPair, h1]
  rw [condB_sum h.hK hP hπ₀ h.int (h.lfE_lip hπ₀) I (fun t => w t * condB P π₀ H l (g' t) ω) (g := g)
    (fun t ht => (hg t ht).nice h) l ω]
  exact Finset.sum_congr rfl fun t _ => by ring

omit [NormedSpace ℝ M] [BorelSpace M] [SecondCountableTopology M] [IsFiniteMeasure π₀] h hP hπ₀ in
lemma pb_sum_prod {T : Type*} (I : Finset T) (w : T → ℝ) {C : ℝ} {g g' : T → Branch M r × S → ℝ}
    (hg : ∀ t ∈ I, OB C (g t)) (hg' : ∀ t ∈ I, OB C (g' t)) :
    PB (∑ t ∈ I, |w t| * (C * C)) fun x y => ∑ t ∈ I, w t * (g t x * g' t y) :=
  PB.sum I fun t ht => ((hg t ht).pair (hg' t ht)).const_mul (w t)

end PairCalc

section FinalNk

variable {M S : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] {N k : ℕ} {r : ℕ} {P : ℕ → Measure M}
  {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {sv : Fin N × Fin k → Branch M r × S → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hsm : ∀ α, Measurable (sv α)) (hsB : ∀ x, ∑ α, sv α x ^ 2 ≤ B)
include h hP hπ₀ hB hsm hsB

/-- `S_l = Ẽ[Γ¹² | 𝒢_l]`. -/
def Sl (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (sv : Fin N × Fin k → Branch M r × S → ℝ)
    (l : ℕ) (ω : Branch M r) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => condPair P π₀ H l (fun x y => GmS sv x y a b) ω

omit [IsFiniteMeasure π₀] h hP hπ₀ hB hsm hsB in
lemma Gm_apply (x y : Branch M r × S) (a b : Fin k) :
    GmS sv x y a b = (N : ℝ)⁻¹ * ∑ i, sv (i, a) x * sv (i, b) y := rfl

lemma Sl_eq {l : ℕ} (ω : Branch M r) (a b : Fin k) :
    Sl P π₀ H sv l ω a b = (N : ℝ)⁻¹ * ∑ i, Mv P π₀ H sv l (i, a) ω * Mv P π₀ H sv l (i, b) ω := by
  have e : Sl P π₀ H sv l ω a b =
      condPair P π₀ H l (fun x y => ∑ i ∈ univ, (fun _ => (N : ℝ)⁻¹) i * ((fun i => sv (i, a)) i x *
        (fun i => sv (i, b)) i y)) ω := by
    simp only [Sl, Matrix.of_apply, Gm_apply, Finset.mul_sum]
  rw [e, condPair_sum_prod h hP hπ₀ (l := l) univ (fun _ => (N : ℝ)⁻¹) (C := √B)
    (fun i _ => sv_OB h hP hπ₀ hB hsm hsB _) (fun i _ => sv_OB h hP hπ₀ hB hsm hsB _) ω, Finset.mul_sum]
  rfl

lemma Sl_upTo (l : ℕ) (ω₁ ω₂ : Branch M r) (h12 : ∀ i : Fin (r + 1), (i : ℕ) ≤ l → ω₁ i = ω₂ i) :
    Sl P π₀ H sv l ω₁ = Sl P π₀ H sv l ω₂ := by
  ext a b
  rw [Sl_eq h hP hπ₀ hB hsm hsB, Sl_eq h hP hπ₀ hB hsm hsB]
  refine congrArg (fun t => (N : ℝ)⁻¹ * t) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Mv_upTo h hP hπ₀ hB hsm hsB l (i, a) ω₁ ω₂ h12, Mv_upTo h hP hπ₀ hB hsm hsB l (i, b) ω₁ ω₂ h12]

lemma Sl_symm (l : ℕ) (ω : Branch M r) : (Sl P π₀ H sv l ω)ᵀ = Sl P π₀ H sv l ω := by
  ext a b
  rw [Matrix.transpose_apply, Sl_eq h hP hπ₀ hB hsm hsB, Sl_eq h hP hπ₀ hB hsm hsB]
  congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma Gm_PB (a b : Fin k) : PB ((N : ℝ)⁻¹ * ∑ _i : Fin N, √B * √B) fun x y => GmS sv x y a b := by
  have := (PB.sum univ fun i (_ : i ∈ univ) =>
    (sv_OB h hP hπ₀ hB hsm hsB (i, a)).pair (sv_OB h hP hπ₀ hB hsm hsB (i, b))).const_mul ((N : ℝ)⁻¹)
  rw [abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))] at this
  exact this

lemma frobGm_PB (l : ℕ) (hlr : l ≤ r) :
    ∃ C, PB C fun x y => frob (GmS sv x y - Sl P π₀ H sv l x.1) (GmS sv x y - Sl P π₀ H sv l x.1) := by
  have hS : ∀ a b, OB (((N : ℝ)⁻¹ * ∑ _i : Fin N, √B * √B)) fun ω => Sl P π₀ H sv l ω a b := fun a b =>
    ⟨by
      have := (h.condPair_OB hP hπ₀ hlr (Gm_PB h hP hπ₀ hB hsm hsB a b)).1
      simpa [Sl] using this,
     fun ω => by have := (h.condPair_OB hP hπ₀ hlr (Gm_PB h hP hπ₀ hB hsm hsB a b)).2 ω; simpa [Sl] using this⟩
  have hD : ∀ a b, ∃ C, PB C fun x y : Branch M r × S => GmS sv x y a b - Sl P π₀ H sv l x.1 a b := fun a b => by
    have h2 : PB ((N : ℝ)⁻¹ * ∑ _i : Fin N, √B * √B) fun x _y : Branch M r × S => Sl P π₀ H sv l x.1 a b :=
      ⟨((hS a b).1.comp measurable_fst).comp measurable_fst, fun x y => (hS a b).2 x.1⟩
    have := (Gm_PB h hP hπ₀ hB hsm hsB a b).add (h2.const_mul (-1))
    have e : (fun x y : Branch M r × S => GmS sv x y a b - Sl P π₀ H sv l x.1 a b) =
        fun x y => GmS sv x y a b + -1 * Sl P π₀ H sv l x.1 a b := by funext x y; ring
    rw [e]; exact ⟨_, this⟩
  choose CD hD using hD
  have := PB.sum (C := fun a => ∑ b, CD a b * CD a b) univ fun a (_ : a ∈ univ) =>
    PB.sum (C := fun b => CD a b * CD a b) univ fun b (_ : b ∈ univ) => (hD a b).mul (hD a b)
  have e : (fun x y : Branch M r × S => frob (GmS sv x y - Sl P π₀ H sv l x.1) (GmS sv x y - Sl P π₀ H sv l x.1)) =
      fun x y => ∑ a, ∑ b, (GmS sv x y a b - Sl P π₀ H sv l x.1 a b) * (GmS sv x y a b - Sl P π₀ H sv l x.1 a b) := by
    funext x y; simp only [frob, Matrix.sub_apply]
  rw [e]; exact ⟨_, this⟩

set_option maxHeartbeats 2000000 in
/-- **Step 1** pointwise: `Ẽ[‖Γ¹² − S_l‖² | 𝒢_l] ≤ (2√k B/N²) ‖C_l‖_F`. -/
lemma condPair_frob_le {l : ℕ} (hl : l ≤ r) (ω : Branch M r) :
    condPair P π₀ H l (fun x y => frob (GmS sv x y - Sl P π₀ H sv l x.1) (GmS sv x y - Sl P π₀ H sv l x.1)) ω ≤
      ((N : ℝ)⁻¹) ^ 2 * (2 * √k * B * √(∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2)) := by
  rw [condPair_upTo_arg (G := fun ω₁ x y => frob (GmS sv x y - Sl P π₀ H sv l ω₁) (GmS sv x y - Sl P π₀ H sv l ω₁))
    (fun ω₁ ω₂ h12 => by simp only [Sl_upTo h hP hπ₀ hB hsm hsB l ω₁ ω₂ h12]) ω]
  set Mm := fun α => Mv P π₀ H sv l α ω
  set Qm := fun α β => Qv P π₀ H sv l α β ω
  have hOB := fun α => sv_OB h hP hπ₀ hB hsm hsB α
  -- the pieces
  have e1 : ∀ x y, frob (GmS sv x y - Sl P π₀ H sv l ω) (GmS sv x y - Sl P π₀ H sv l ω) = ∑ a, ∑ b,
      (∑ ij ∈ (univ : Finset (Fin N × Fin N)), ((N : ℝ)⁻¹) ^ 2 *
          ((sv (ij.1, a) x * sv (ij.2, a) x) * (sv (ij.1, b) y * sv (ij.2, b) y)) +
        ((∑ i ∈ (univ : Finset (Fin N)), (-2 * Sl P π₀ H sv l ω a b * (N : ℝ)⁻¹) * (sv (i, a) x * sv (i, b) y)) + Sl P π₀ H sv l ω a b ^ 2)) :=
    fun x y => by
    simp only [frob, Matrix.sub_apply, Gm_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    set A := ∑ i, sv (i, a) x * sv (i, b) y
    have h1 : ∑ ij ∈ (univ : Finset (Fin N × Fin N)), ((N : ℝ)⁻¹) ^ 2 *
        ((sv (ij.1, a) x * sv (ij.2, a) x) * (sv (ij.1, b) y * sv (ij.2, b) y)) = ((N : ℝ)⁻¹) ^ 2 * A ^ 2 := by
      rw [Fintype.sum_prod_type, pow_two A, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i ∈ (univ : Finset (Fin N)), (-2 * Sl P π₀ H sv l ω a b * (N : ℝ)⁻¹) * (sv (i, a) x * sv (i, b) y) =
        (-2 * Sl P π₀ H sv l ω a b * (N : ℝ)⁻¹) * A := by rw [← Finset.mul_sum]
    rw [h1, h2]; ring
  rw [show (fun x y => frob (GmS sv x y - Sl P π₀ H sv l ω) (GmS sv x y - Sl P π₀ H sv l ω)) = _ from funext fun x => funext fun y => e1 x y]
  have hsvv := fun α β => svv_OB h hP hπ₀ hB hsm hsB α β
  have P4 : ∀ a b, PB _ fun x y => ∑ ij ∈ (univ : Finset (Fin N × Fin N)), ((N : ℝ)⁻¹) ^ 2 *
      ((sv (ij.1, a) x * sv (ij.2, a) x) * (sv (ij.1, b) y * sv (ij.2, b) y)) := fun a b =>
    pb_sum_prod univ (fun _ => ((N : ℝ)⁻¹) ^ 2) (g := fun (ij : Fin N × Fin N) x => sv (ij.1, a) x * sv (ij.2, a) x)
      (g' := fun (ij : Fin N × Fin N) y => sv (ij.1, b) y * sv (ij.2, b) y) (fun ij _ => hsvv _ _) fun ij _ => hsvv _ _
  have P2 : ∀ a b, PB _ fun x y => ∑ i ∈ (univ : Finset (Fin N)), (-2 * Sl P π₀ H sv l ω a b * (N : ℝ)⁻¹) *
      (sv (i, a) x * sv (i, b) y) := fun a b =>
    pb_sum_prod univ (fun _ => -2 * Sl P π₀ H sv l ω a b * (N : ℝ)⁻¹) (g := fun i => sv (i, a)) (g' := fun i => sv (i, b))
      (fun i _ => hOB _) fun i _ => hOB _
  rw [h.condPair_sum hP hπ₀ hl univ (fun a _ => PB.sum univ fun b _ => (P4 a b).add ((P2 a b).add (PB.const _))) ω]
  have hab : ∀ a b, condPair P π₀ H l (fun x y => ∑ ij ∈ (univ : Finset (Fin N × Fin N)), ((N : ℝ)⁻¹) ^ 2 *
          ((sv (ij.1, a) x * sv (ij.2, a) x) * (sv (ij.1, b) y * sv (ij.2, b) y)) +
        ((∑ i ∈ (univ : Finset (Fin N)), (-2 * Sl P π₀ H sv l ω a b * (N : ℝ)⁻¹) * (sv (i, a) x * sv (i, b) y)) + Sl P π₀ H sv l ω a b ^ 2)) ω =
      ((N : ℝ)⁻¹) ^ 2 * (∑ i, ∑ j, Qm (i, a) (j, a) * Qm (i, b) (j, b)) - Sl P π₀ H sv l ω a b ^ 2 := fun a b => by
    rw [h.condPair_add hP hπ₀ hl (P4 a b) ((P2 a b).add (PB.const _)),
      h.condPair_add hP hπ₀ hl (P2 a b) (PB.const _), h.condPair_const hP hπ₀ hl,
      condPair_sum_prod h hP hπ₀ univ _ (fun ij _ => hsvv _ _) (fun ij _ => hsvv _ _),
      condPair_sum_prod h hP hπ₀ univ _ (fun i _ => hOB _) (fun i _ => hOB _)]
    have hc : Sl P π₀ H sv l ω a b = (N : ℝ)⁻¹ * ∑ i, Mm (i, a) * Mm (i, b) := Sl_eq h hP hπ₀ hB hsm hsB ω a b
    have e4 : ∑ ij ∈ (univ : Finset (Fin N × Fin N)), ((N : ℝ)⁻¹) ^ 2 *
        (condB P π₀ H l (fun x => sv (ij.1, a) x * sv (ij.2, a) x) ω *
          condB P π₀ H l (fun y => sv (ij.1, b) y * sv (ij.2, b) y) ω) =
        ((N : ℝ)⁻¹) ^ 2 * (∑ i, ∑ j, Qm (i, a) (j, a) * Qm (i, b) (j, b)) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; rfl
    have e2 : ∑ i ∈ (univ : Finset (Fin N)), (-2 * Sl P π₀ H sv l ω a b * (N : ℝ)⁻¹) *
        (condB P π₀ H l (sv (i, a)) ω * condB P π₀ H l (sv (i, b)) ω) = -2 * Sl P π₀ H sv l ω a b * Sl P π₀ H sv l ω a b := by
      rw [← Finset.mul_sum, hc]
      simp only [Mm, Mv]; ring
    rw [e4, e2]; ring
  rw [Finset.sum_congr rfl fun a _ => by
    rw [h.condPair_sum hP hπ₀ hl univ (fun b _ => (P4 a b).add ((P2 a b).add (PB.const _))) ω]]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hab a b]
  have key := stepone_alg Qm Mm (Cm_symm h hP hπ₀ hB hsm hsB l ω)
    (fun w => (Hm_bounds h hP hπ₀ hB hsm hsB hl w ω).2.2.1) (sum_Qv_le h hP hπ₀ hB hsm hsB hl ω)
  have hc2 : ∀ a b, Sl P π₀ H sv l ω a b ^ 2 = ((N : ℝ)⁻¹) ^ 2 * (∑ i, Mm (i, a) * Mm (i, b)) ^ 2 := fun a b => by
    rw [Sl_eq h hP hπ₀ hB hsm hsB ω a b]; ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hc2 a b]]
  have e : ∑ a, ∑ b, (((N : ℝ)⁻¹) ^ 2 * (∑ i, ∑ j, Qm (i, a) (j, a) * Qm (i, b) (j, b)) -
      ((N : ℝ)⁻¹) ^ 2 * (∑ i, Mm (i, a) * Mm (i, b)) ^ 2) = ((N : ℝ)⁻¹) ^ 2 * ∑ a, ∑ b,
        ((∑ i, ∑ j, Qm (i, a) (j, a) * Qm (i, b) (j, b)) - (∑ i, Mm (i, a) * Mm (i, b)) ^ 2) := by
    simp only [Finset.mul_sum, mul_sub]
  rw [e]
  exact mul_le_mul_of_nonneg_left key (sq_nonneg _)

omit [IsFiniteMeasure π₀] h hP hπ₀ hB hsm hsB in
lemma skewPart_sub_symm {k : ℕ} (A S : Matrix (Fin k) (Fin k) ℝ) (hS : Sᵀ = S) : skewPart (A - S) = skewPart A := by
  have hSab : ∀ a b, S b a = S a b := fun a b => by rw [← Matrix.transpose_apply S a b, hS]
  ext a b
  simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul, hSab a b]
  ring

/-- **`lem:skew_vanish`**, first inequality: `E⟨‖skw Γ¹²‖²⟩ ≤ δ Σ_l E⟨‖Γ¹² − S_l‖²⟩_l`. -/
theorem skew_le_thermal :
    pairB P π₀ H (fun _ x y => frob (skewPart (GmS sv x y)) (skewPart (GmS sv x y))) ≤
      pairB P π₀ H (fun l x y => frob (GmS sv x y - Sl P π₀ H sv l x.1) (GmS sv x y - Sl P π₀ H sv l x.1)) := by
  simp only [pairB]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl => ?_) (dl_pos r).le
  have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
  obtain ⟨C, hC⟩ := frobGm_PB h hP hπ₀ hB hsm hsB l hlr
  have hG := fun a b => Gm_PB h hP hπ₀ hB hsm hsB (P := P) (π₀ := π₀) (H := H) a b
  set G0 := (N : ℝ)⁻¹ * ∑ _i : Fin N, √B * √B
  have hsk : ∀ a b, PB (|1 / 2| * (G0 + |(-1 : ℝ)| * G0)) fun x y => skewPart (GmS sv x y) a b := fun a b => by
    have := ((hG a b).add (((hG b a).const_mul (-1)))).const_mul (1 / 2)
    have e : (fun x y : Branch M r × S => skewPart (GmS sv x y) a b) =
        fun x y => 1 / 2 * (GmS sv x y a b + -1 * GmS sv x y b a) := by
      funext x y; simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]; ring
    rw [e]; exact this
  set G1 := |1 / 2| * (G0 + |(-1 : ℝ)| * G0)
  have hF : PB (∑ _a : Fin k, ∑ _b : Fin k, G1 * G1)
      fun x y : Branch M r × S => frob (skewPart (GmS sv x y)) (skewPart (GmS sv x y)) := by
    have := PB.sum (C := fun _ => ∑ _b : Fin k, G1 * G1) univ fun a (_ : a ∈ univ) =>
      PB.sum (C := fun _ => G1 * G1) univ fun b (_ : b ∈ univ) => (hsk a b).mul (hsk a b)
    have e : (fun x y : Branch M r × S => frob (skewPart (GmS sv x y)) (skewPart (GmS sv x y))) =
        fun x y => ∑ a, ∑ b, skewPart (GmS sv x y) a b * skewPart (GmS sv x y) a b := by
      funext x y; simp only [frob]
    rw [e]; exact this
  refine h.lev_mono hP hπ₀ hlr hF hC fun x y => ?_
  rw [← skewPart_sub_symm (GmS sv x y) (Sl P π₀ H sv l x.1) (Sl_symm h hP hπ₀ hB hsm hsB l x.1)]
  exact frob_skewPart_le _

lemma frobConst_PB (c : Matrix (Fin k) (Fin k) ℝ) :
    ∃ C, PB C fun x y : Branch M r × S => frob (GmS sv x y - c) (GmS sv x y - c) := by
  have hD : ∀ a b, ∃ C, PB C fun x y : Branch M r × S => GmS sv x y a b - c a b := fun a b => by
    have := (Gm_PB h hP hπ₀ hB hsm hsB a b).add (PB.const (X := Branch M r × S) (-c a b))
    exact ⟨_, by simpa only [sub_eq_add_neg] using this⟩
  choose CD hD using hD
  have := PB.sum (C := fun a => ∑ b, CD a b * CD a b) univ fun a (_ : a ∈ univ) =>
    PB.sum (C := fun b => CD a b * CD a b) univ fun b (_ : b ∈ univ) => (hD a b).mul (hD a b)
  have e : (fun x y : Branch M r × S => frob (GmS sv x y - c) (GmS sv x y - c)) =
      fun x y => ∑ a, ∑ b, (GmS sv x y a b - c a b) * (GmS sv x y a b - c a b) := by
    funext x y; simp only [frob, Matrix.sub_apply]
  rw [e]; exact ⟨_, this⟩

set_option maxHeartbeats 1000000 in
/-- `eq:Wsplit` given `𝒢_l`: `Ẽ[‖Γ − c‖² | 𝒢_l] = ‖S_l − c‖² + Ẽ[‖Γ − S_l‖² | 𝒢_l]`. -/
lemma condPair_split {l : ℕ} (hl : l ≤ r) (c : Matrix (Fin k) (Fin k) ℝ) (ω : Branch M r) :
    condPair P π₀ H l (fun x y => frob (GmS sv x y - c) (GmS sv x y - c)) ω =
      frob (Sl P π₀ H sv l ω - c) (Sl P π₀ H sv l ω - c) +
        condPair P π₀ H l (fun x y => frob (GmS sv x y - Sl P π₀ H sv l x.1) (GmS sv x y - Sl P π₀ H sv l x.1)) ω := by
  rw [condPair_upTo_arg (G := fun ω₁ x y => frob (GmS sv x y - Sl P π₀ H sv l ω₁) (GmS sv x y - Sl P π₀ H sv l ω₁))
    (fun ω₁ ω₂ h12 => by simp only [Sl_upTo h hP hπ₀ hB hsm hsB l ω₁ ω₂ h12]) ω]
  have pt : ∀ x y, frob (GmS sv x y - c) (GmS sv x y - c) =
      frob (GmS sv x y - Sl P π₀ H sv l ω) (GmS sv x y - Sl P π₀ H sv l ω) +
        (∑ a, ∑ b, (2 * (Sl P π₀ H sv l ω a b - c a b)) * GmS sv x y a b +
          ∑ a, ∑ b, ((Sl P π₀ H sv l ω a b - c a b) ^ 2 -
            2 * (Sl P π₀ H sv l ω a b - c a b) * Sl P π₀ H sv l ω a b)) := fun x y => by
    simp only [frob, Matrix.sub_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [show (fun x y => frob (GmS sv x y - c) (GmS sv x y - c)) = _ from funext fun x => funext fun y => pt x y]
  obtain ⟨C1, hC1⟩ := frobConst_PB h hP hπ₀ hB hsm hsB (Sl P π₀ H sv l ω)
  have hG := fun a b => Gm_PB h hP hπ₀ hB hsm hsB (P := P) (π₀ := π₀) (H := H) a b
  have hlin : ∀ a, PB _ fun x y : Branch M r × S => ∑ b, (2 * (Sl P π₀ H sv l ω a b - c a b)) * GmS sv x y a b :=
    fun a => PB.sum univ fun b _ => (hG a b).const_mul _
  rw [h.condPair_add hP hπ₀ hl hC1 ((PB.sum univ fun a _ => hlin a).add (PB.const _)),
    h.condPair_add hP hπ₀ hl (PB.sum univ fun a _ => hlin a) (PB.const _), h.condPair_const hP hπ₀ hl,
    h.condPair_sum hP hπ₀ hl univ (fun a _ => hlin a) ω]
  have hab : ∀ a, condPair P π₀ H l (fun x y => ∑ b, (2 * (Sl P π₀ H sv l ω a b - c a b)) * GmS sv x y a b) ω =
      ∑ b, (2 * (Sl P π₀ H sv l ω a b - c a b)) * Sl P π₀ H sv l ω a b := fun a => by
    rw [h.condPair_sum hP hπ₀ hl univ (fun b _ => (hG a b).const_mul _) ω]
    exact Finset.sum_congr rfl fun b _ => by rw [h.condPair_const_mul hP hπ₀ hl (hG a b)]; rfl
  rw [Finset.sum_congr rfl fun a _ => hab a]
  have e : frob (Sl P π₀ H sv l ω - c) (Sl P π₀ H sv l ω - c) =
      ∑ a, ∑ b, (2 * (Sl P π₀ H sv l ω a b - c a b)) * Sl P π₀ H sv l ω a b +
        ∑ a, ∑ b, ((Sl P π₀ H sv l ω a b - c a b) ^ 2 -
          2 * (Sl P π₀ H sv l ω a b - c a b) * Sl P π₀ H sv l ω a b) := by
    simp only [frob, Matrix.sub_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e]; ring

lemma Sl_OB {l : ℕ} (hl : l ≤ r) (a b : Fin k) :
    OB ((N : ℝ)⁻¹ * ∑ _i : Fin N, √B * √B) fun ω => Sl P π₀ H sv l ω a b := by
  have := h.condPair_OB hP hπ₀ hl (Gm_PB h hP hπ₀ hB hsm hsB (P := P) (π₀ := π₀) (H := H) a b)
  exact ⟨by simpa [Sl] using this.1, fun ω => by simpa [Sl] using this.2 ω⟩

lemma frobSl_OB {l : ℕ} (hl : l ≤ r) (c : Matrix (Fin k) (Fin k) ℝ) :
    ∃ C, OB C fun ω => frob (Sl P π₀ H sv l ω - c) (Sl P π₀ H sv l ω - c) := by
  have hD : ∀ a b, ∃ C, OB C fun ω => Sl P π₀ H sv l ω a b - c a b := fun a b => by
    have := (Sl_OB h hP hπ₀ hB hsm hsB hl a b).add (OB.const (X := Branch M r) (-c a b))
    exact ⟨_, by simpa only [sub_eq_add_neg] using this⟩
  choose CD hD using hD
  have := OB.sum (C := fun a => ∑ b, CD a b * CD a b) univ fun a (_ : a ∈ univ) =>
    OB.sum (C := fun b => CD a b * CD a b) univ fun b (_ : b ∈ univ) => (hD a b).mul (hD a b)
  have e : (fun ω => frob (Sl P π₀ H sv l ω - c) (Sl P π₀ H sv l ω - c)) =
      fun ω => ∑ a, ∑ b, (Sl P π₀ H sv l ω a b - c a b) * (Sl P π₀ H sv l ω a b - c a b) := by
    funext ω; simp only [frob, Matrix.sub_apply]
  rw [e]; exact ⟨_, this⟩

/-- `eq:Wsplit` at one level. -/
lemma lev_split {l : ℕ} (hl : l ≤ r) (c : Matrix (Fin k) (Fin k) ℝ) :
    lev P π₀ H l (fun x y => frob (GmS sv x y - c) (GmS sv x y - c)) =
      lev P π₀ H l (fun x _ => frob (Sl P π₀ H sv l x.1 - c) (Sl P π₀ H sv l x.1 - c)) +
        lev P π₀ H l (fun x y => frob (GmS sv x y - Sl P π₀ H sv l x.1) (GmS sv x y - Sl P π₀ H sv l x.1)) := by
  obtain ⟨C1, hC1⟩ := frobSl_OB h hP hπ₀ hB hsm hsB hl c
  obtain ⟨C2, hC2⟩ := frobGm_PB h hP hπ₀ hB hsm hsB l hl
  have h1 : ∀ ω, condPair P π₀ H l (fun x _ => frob (Sl P π₀ H sv l x.1 - c) (Sl P π₀ H sv l x.1 - c)) ω =
      frob (Sl P π₀ H sv l ω - c) (Sl P π₀ H sv l ω - c) := fun ω => by
    rw [condPair_upTo_arg (G := fun ω₁ (_ _ : Branch M r × S) => frob (Sl P π₀ H sv l ω₁ - c) (Sl P π₀ H sv l ω₁ - c))
      (fun ω₁ ω₂ h12 => by simp only [Sl_upTo h hP hπ₀ hB hsm hsB l ω₁ ω₂ h12]) ω]
    exact h.condPair_const hP hπ₀ hl _ ω
  simp only [lev_eq_tlt]
  rw [show condPair P π₀ H l (fun x y => frob (GmS sv x y - c) (GmS sv x y - c)) = fun ω =>
      frob (Sl P π₀ H sv l ω - c) (Sl P π₀ H sv l ω - c) +
        condPair P π₀ H l (fun x y => frob (GmS sv x y - Sl P π₀ H sv l x.1) (GmS sv x y - Sl P π₀ H sv l x.1)) ω
      from funext fun ω => condPair_split h hP hπ₀ hB hsm hsB hl c ω,
    show condPair P π₀ H l (fun x _ => frob (Sl P π₀ H sv l x.1 - c) (Sl P π₀ H sv l x.1 - c)) = fun ω =>
      frob (Sl P π₀ H sv l ω - c) (Sl P π₀ H sv l ω - c) from funext h1]
  exact h.tlt_add hP hπ₀ hC1 (h.condPair_OB hP hπ₀ hl hC2)

end FinalNk

section Main

variable {M S : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] {N k : ℕ} {r : ℕ} {P : ℕ → Measure M}
  {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {sv : Fin N × Fin k → Branch M r × S → ℝ} {CS : ℝ} (hCS : 0 < CS)
  (hN : 0 < N) (hsm : ∀ α, Measurable (sv α)) (hsB : ∀ x, ∑ α, sv α x ^ 2 ≤ N * CS)
  {v : ℕ → Fin N × Fin k → M} {gl : ℕ → Fin N × Fin k → M → ℝ} {Tt : ℕ → Fin N × Fin k → Fin N × Fin k → ℝ}
  (hv : ∀ (j : Fin (r + 1)), 1 ≤ (j : ℕ) → ∀ α, IbpDir (P j) (gl j α) (v j α))
  (hglc : ∀ j γ, Continuous (gl j γ)) (hglle : ∀ j γ z, |gl j γ z| ≤ ‖z‖)
  (hglv : ∀ j γ α z (s : ℝ), gl j γ (z + s • v j α) = gl j γ z + s * (if γ = α then 1 else 0))
  (hHd : ∀ (j : Fin (r + 1)), 1 ≤ (j : ℕ) → ∀ α, DirD j (v j α) (fun x => H x.1 x.2) (Hp Tt sv j α))
  (hsd : ∀ (j : Fin (r + 1)), 1 ≤ (j : ℕ) → ∀ α γ, DirD j (v j α) (sv γ) fun _ => 0)
  {μ : ℝ} (hμ : 0 < μ)
  (hTlow : ∀ j, 1 ≤ j → j ≤ r → ∀ w : Fin N × Fin k → ℝ,
    (μ * dl r) * ∑ γ, w γ ^ 2 ≤ ∑ κ, (∑ γ, w γ * Tt j γ κ) ^ 2)
  (hTs : ∀ j α β, Tt j α β = Tt j β α)
include h hP hπ₀ hCS hN hsm hsB hv hglc hglle hglv hHd hsd hμ hTlow hTs

/-- **`lem:skew_vanish`**, second inequality, in the abstract form. -/
theorem skew_thermal_bound :
    pairB P π₀ H (fun l x y => frob (GmS sv x y - Sl P π₀ H sv l x.1) (GmS sv x y - Sl P π₀ H sv l x.1)) ≤
      5 * √k * CS ^ 2 * ((μ * N * CS) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ)) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set B := (N : ℝ) * CS
  have hB : 0 ≤ B := by positivity
  have hBpos : 0 < B := by positivity
  have hd := dl_pos r
  have hc₀ : 0 < μ * dl r := mul_pos hμ hd
  have hsum := sum_frob_Cm h hP hπ₀ hB hsm hsB hv hglc hglle hglv hHd hsd hc₀ hTlow hTs hBpos
  set K' := ((N : ℝ)⁻¹) ^ 2 * (2 * √k * B)
  have hK' : 0 ≤ K' := by positivity
  have hlev : ∀ l ∈ range (r + 1), lev P π₀ H l (fun x y => frob (GmS sv x y - Sl P π₀ H sv l x.1)
      (GmS sv x y - Sl P π₀ H sv l x.1)) ≤ K' * tlt P (lfE π₀ H) (fun ω => √(∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2)) :=
    fun l hl => by
    have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
    obtain ⟨C, hC⟩ := frobGm_PB h hP hπ₀ hB hsm hsB l hlr
    obtain ⟨D, hD⟩ := frob_OB h hP hπ₀ hB hsm hsB fun α β => Cm_OB h hP hπ₀ hB hsm hsB hlr α β
    rw [lev_eq_tlt, ← tlt_const_mul]
    refine h.tlt_mono hP hπ₀ (h.condPair_OB hP hπ₀ hlr hC) ((sqrt_OB h hP hπ₀ hB hsm hsB hD).const_mul K') fun ω => ?_
    have := condPair_frob_le h hP hπ₀ hB hsm hsB hlr ω
    simp only [K']; linarith
  have h1 : pairB P π₀ H (fun l x y => frob (GmS sv x y - Sl P π₀ H sv l x.1) (GmS sv x y - Sl P π₀ H sv l x.1)) ≤
      K' * ((1 + √2) * B * (dl r / ((μ * dl r) * B) + 2 * dl r) ^ (1 / 3 : ℝ)) := by
    simp only [pairB]
    calc dl r * ∑ l ∈ range (r + 1), lev P π₀ H l _ ≤
          dl r * ∑ l ∈ range (r + 1), K' * tlt P (lfE π₀ H) (fun ω => √(∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlev) hd.le
      _ = K' * (dl r * ∑ l ∈ range (r + 1), tlt P (lfE π₀ H) fun ω => √(∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hK'
  have hE : K' * ((1 + √2) * B * (dl r / ((μ * dl r) * B) + 2 * dl r) ^ (1 / 3 : ℝ)) =
      2 * (1 + √2) * √k * CS ^ 2 * ((μ * N * CS)⁻¹ + 2 * dl r) ^ (1 / 3 : ℝ) := by
    have e : dl r / ((μ * dl r) * B) = (μ * N * CS)⁻¹ := by
      simp only [B]; field_simp
    rw [e]; simp only [K', B]; field_simp
  refine h1.trans (hE.le.trans ?_)
  · have h3 : ((μ * N * CS)⁻¹ + 2 * dl r) ^ (1 / 3 : ℝ) ≤ (μ * N * CS) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ) := by
      have := Real.rpow_add_le_add_rpow (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ μ * N * CS))
        (by positivity : (0 : ℝ) ≤ 2 * dl r) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)
      rwa [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at this
    have h4 : 2 * (1 + √2) ≤ 5 := by
      have : √2 < 1.5 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have h5 : 0 ≤ (μ * N * CS) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ) := by positivity
    have h6 : 0 ≤ √k * CS ^ 2 := by positivity
    calc 2 * (1 + √2) * √k * CS ^ 2 * ((μ * N * CS)⁻¹ + 2 * dl r) ^ (1 / 3 : ℝ)
        ≤ 2 * (1 + √2) * √k * CS ^ 2 * ((μ * N * CS) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2 * (1 + √2)) * ((√k * CS ^ 2) * ((μ * N * CS) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ))) := by ring
      _ ≤ 5 * ((√k * CS ^ 2) * ((μ * N * CS) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg h6 h5)
      _ = _ := by ring

end Main

end GaussianComparison.Cascade
